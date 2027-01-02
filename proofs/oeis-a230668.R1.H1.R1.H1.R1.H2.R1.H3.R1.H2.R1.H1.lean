import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a230668

private theorem failures : ∀ t : Fin 284,
    let x := 51083 + 180*t.val + 4
    2^(x-1) % x ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m lo hi hm _ h
  let t : Fin 284 := ⟨(m-51083)/180, by omega⟩
  have ht : 51083 + 180*t.val = m := by dsimp [t]; omega
  have bad := failures t
  rw [ht] at bad
  rcases h 2 (by decide) with hp | ⟨_,hp⟩
  · have hd : 3 ∣ m + 2 * 2 := by omega
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  · exact bad hp
