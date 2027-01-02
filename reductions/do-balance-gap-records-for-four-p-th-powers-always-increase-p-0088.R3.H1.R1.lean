import OMAReductions.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3

/-! Separate fourth powers (p = 4) from higher even exponents (p >= 6). -/

namespace OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3_H1_R1

open OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088

/-- Case p = 4 (four fourth powers). -/
def H1 : Prop :=
  ∀ r s : ℕ, r < s → IsRecord 4 r → IsRecord 4 s →
    (∀ t, r < t → t < s → ¬ IsRecord 4 t) → gap 4 s = gap 4 r + 1

/-- Higher even exponents p >= 6. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → 6 ≤ p → ∀ r s : ℕ, r < s → IsRecord p r → IsRecord p s →
    (∀ t, r < t → t < s → ¬ IsRecord p t) → gap p s = gap p r + 1

theorem main : H1 → H2 → OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3.H1 := by
  intro h1 h2 p hev h4 r s hrs hr hs hmid
  by_cases hp4 : p = 4
  · subst hp4; exact h1 r s hrs hr hs hmid
  · exact h2 p hev (by omega) r s hrs hr hs hmid

end OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3_H1_R1
