import FormalConjectures.ErdosProblems.«679»

namespace OMA.R_Erdos679_erdos_679_parts_i_R3

def H1 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n ≥ N,
    ∀ k : ℕ, K < k → k < n →
      (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) <
        (1 + 1 / ((m : ℝ) + 1)) * Real.log k / Real.log (Real.log k)

def H2 : Prop :=
  ∀ k : ℕ, 3 < k → 0 < Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos679.erdos_679.parts.i := by
  intro h1 h2 ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK3, hK⟩ := h1 m
  refine ⟨K, Filter.frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n, hnN, hn⟩ := hK N
  refine ⟨n, hnN, fun k hkK hkn => ?_⟩
  have hpos := h2 k (lt_of_le_of_lt hK3 hkK)
  have hstep := hn k hkK hkn
  have hmul : (1 + 1 / ((m : ℝ) + 1)) * (Real.log k / Real.log (Real.log k)) <
      (1 + ε) * (Real.log k / Real.log (Real.log k)) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  simpa only [mul_div_assoc] using lt_trans (by simpa only [mul_div_assoc] using hstep) hmul

end OMA.R_Erdos679_erdos_679_parts_i_R3
