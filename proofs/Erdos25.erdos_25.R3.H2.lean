import OMAReductions.R_Erdos25_erdos_25_R3

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R3.H2 := by
  intro m a hm
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm0
  have hlt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hm)
  refine ⟨(a % (m : ℤ)).toNat, by omega, fun x => ?_⟩
  change (x : ℤ) % (m : ℤ) = a % (m : ℤ) ↔ x % m = (a % (m : ℤ)).toNat
  rw [← Int.natCast_emod]
  omega
