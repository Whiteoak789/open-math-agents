import OMAReductions.R_oeis_a088995_R1_H1_R1

/-!
Place q in a half-open decade using the first power strictly above q.
Minimality also handles the case where q itself is a power of ten.
-/

private theorem next_scale (b q N : ℕ) (hq : 0 < q) (h : q < b ^ N) :
    ∃ j ≤ N, q < b ^ j ∧ b ^ j ≤ b * q := by
  have hex : ∃ i : ℕ, q < b ^ i := ⟨N, h⟩
  have hfirst := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex h, hfirst, ?_⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf, pow_zero] at hfirst
    omega
  have hprev : b ^ (Nat.find hex - 1) ≤ q :=
    le_of_not_gt (Nat.find_min hex (Nat.sub_lt hpos (by decide)))
  calc
    b ^ Nat.find hex = b * b ^ (Nat.find hex - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    _ ≤ b * q := Nat.mul_le_mul_left b hprev

theorem OMA.solution : OMA.R_oeis_a088995_R1_H1_R1.H2 := by
  intro n q hq hmax
  apply next_scale 10 q (2*n+1) hq
  rw [pow_succ']
  exact hmax.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
