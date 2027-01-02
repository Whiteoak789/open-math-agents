import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R6

-- Step CatchUp.value_of_even_mul_succ_self_div_two.R6.H1
-- Credit: @indexasuna (parent split), @tatashbar (R1), Isaksen, Ismail, Brams and Nealen.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/440443

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R6.H1 := by
  constructor
  · intro N h
    have h1 (q : ℕ) : (4*q+1)*(4*q+1+1)/2 = 2*(4*q^2+3*q)+1 := by
      have he : (4*q+1)*(4*q+1+1) = 2*(2*(4*q^2+3*q)+1) := by ring
      rw [he, Nat.mul_div_cancel_left _ (by decide)]
    have h2 (q : ℕ) : (4*q+2)*(4*q+2+1)/2 = 2*(4*q^2+5*q+1)+1 := by
      have he : (4*q+2)*(4*q+2+1) = 2*(2*(4*q^2+5*q+1)+1) := by ring
      rw [he, Nat.mul_div_cancel_left _ (by decide)]
    have hh := Nat.even_iff.mp h
    have hm : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · omega
    · have he : N = 4*(N/4)+1 := by omega
      rw [he, h1] at hh
      omega
    · have he : N = 4*(N/4)+2 := by omega
      rw [he, h2] at hh
      omega
    · right; omega
  · simp [CatchUp.value, CatchUp.valueAux]
