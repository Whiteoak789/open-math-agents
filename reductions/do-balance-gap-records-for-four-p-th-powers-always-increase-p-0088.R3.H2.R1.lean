import OMAReductions.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3

/-! Separate fifth powers (p = 5) from higher odd exponents (p >= 7). -/

namespace OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3_H2_R1

open OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088

/-- Case p = 5 (four fifth powers). -/
def H1 : Prop :=
  ∀ r s : ℕ, r < s → IsRecord 5 r → IsRecord 5 s →
    (∀ t, r < t → t < s → ¬ IsRecord 5 t) → gap 5 s = gap 5 r + 1

/-- Higher odd exponents p >= 7. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → 7 ≤ p → ∀ r s : ℕ, r < s → IsRecord p r → IsRecord p s →
    (∀ t, r < t → t < s → ¬ IsRecord p t) → gap p s = gap p r + 1

theorem main : H1 → H2 → OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3.H2 := by
  intro h1 h2 p hodd h4 r s hrs hr hs hmid
  by_cases hp5 : p = 5
  · subst hp5; exact h1 r s hrs hr hs hmid
  · exact h2 p hodd (by omega) r s hrs hr hs hmid

end OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3_H2_R1
