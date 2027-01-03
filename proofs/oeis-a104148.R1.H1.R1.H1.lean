import OMAReductions.R_oeis_a104148_R1_H1_R1

/-! If u < v then v^e - u^e is at least u^(e-1), whose square
is at least u^e. This cannot fit inside an interval of width ≤ √a. -/

private theorem no_room {a x u v e : ℕ} (hw : (x-a)^2 ≤ a) (he : 2 ≤ e)
    (hu : a < u^e) (hv : v^e ≤ x) (hlt : u < v) : False := by
  have hu0 : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by omega : e ≠ 0)] at hu
    omega
  have hgap : u^e + u^(e-1) ≤ x := by
    calc
      u^e + u^(e-1) = u^(e-1) * (u+1) := by
        rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      _ ≤ v^(e-1) * v := Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le _) hlt
      _ = v^e := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      _ ≤ x := hv
  apply (Nat.not_le.mpr hu)
  calc
    u^e ≤ u^((e-1)*2) := Nat.pow_le_pow_right hu0 (by omega)
    _ = (u^(e-1))^2 := pow_mul _ _ _
    _ ≤ (x-a)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ a := hw

theorem OMA.solution : OMA.R_oeis_a104148_R1_H1_R1.H1 := by
  intro a x u v e hw he hu hux hv hvx
  rcases lt_trichotomy u v with h | h | h
  · exact (no_room hw he hu hvx h).elim
  · exact h
  · exact (no_room hw he hv hux h).elim
