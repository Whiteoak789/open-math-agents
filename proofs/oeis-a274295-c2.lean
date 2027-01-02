import OMAStatements.S_oeis_a274295_c2
-- Problem: oeis-a274295-c2
-- Upstream: open-math-agents statements/oeis-a274295-c2.lean (declaration OMA.S_oeis_a274295_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Closed form for A274295 via hockey-stick and Pascal identities, followed by Mathar's 6th-order recurrence via the central binomial ratio identity. -/
namespace OMA.P1
open OMA.S_oeis_a274295_c2

private lemma sum_choose_hockey (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (k + i).choose k = (k + m + 1).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (m + 1) + 1 = (k + m + 1) + 1 := by omega
    have h2 : k + (m + 1) = k + m + 1 := by omega
    rw [h1, h2]
    conv_rhs => rw [Nat.choose_succ_succ]
    rw [add_comm]

private lemma a_closed_form (n : ℕ) (hn : 3 ≤ n) :
    a n = (2 * (n - 3)).choose (n - 3) + (2 * (n - 2)).choose (n - 2) +
      (2 * n ^ 2 + 12 - 9 * n) := by
  have ha_def : a n = n + (2 * n - 6).choose (n - 3) + (2 * n - 5).choose (n - 3) +
      (n - 1).choose (n - 3) +
      ∑ i ∈ Finset.Icc 1 (n - 3), ((n + i - 3).choose (n - 3) + (2 * n - i - 5)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rfl
  rw [ha_def, Finset.sum_add_distrib]
  -- 1. Hockey-stick sum of binomial coefficients
  have hbin : ∑ i ∈ Finset.Icc 1 (n - 3), (n + i - 3).choose (n - 3) + 1 =
      (2 * n - 5).choose (n - 2) := by
    have h0 := sum_choose_hockey (n - 3) (n - 3)
    rw [Finset.sum_range_succ'] at h0
    simp only [add_zero, Nat.choose_self] at h0
    have hbij : ∑ i ∈ Finset.Icc 1 (n - 3), (n + i - 3).choose (n - 3) =
        ∑ i ∈ Finset.range (n - 3), (n - 3 + (i + 1)).choose (n - 3) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        congr 1; omega
    rw [hbij, h0]
    congr 1 <;> omega
  -- 2. Pascal identity for C(2n-5, n-3) + C(2n-5, n-2) = C(2(n-2), n-2)
  have hpascal : (2 * n - 5).choose (n - 3) + (2 * n - 5).choose (n - 2) =
      (2 * (n - 2)).choose (n - 2) := by
    have h1 : 2 * (n - 2) = (2 * n - 5) + 1 := by omega
    have h2 : n - 2 = (n - 3) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
  -- 3. Polynomial sum: 2 * (∑_{i=1}^{n-3} (2n - i - 5)) = (n - 3) * (3n - 8)
  have hlin : 2 * ∑ i ∈ Finset.Icc 1 (n - 3), (2 * n - i - 5) = (n - 3) * (3 * n - 8) := by
    have hgen : ∀ m : ℕ, m ≤ n - 3 →
        2 * ∑ i ∈ Finset.Icc 1 m, (2 * n - i - 5) = m * (4 * n - m - 11) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add,
          ih (by omega)]
        zify [show 11 ≤ 4 * n - m by omega, show m ≤ 4 * n by omega,
          show 11 ≤ 4 * n - (m + 1) by omega, show m + 1 ≤ 4 * n by omega,
          show 5 ≤ 2 * n - (m + 1) by omega, show m + 1 ≤ 2 * n by omega]
        ring
    have h := hgen (n - 3) le_rfl
    rw [h]
    congr 1; omega
  -- 4. C(n - 1, n - 3) = C(n - 1, 2) => 2 * C(n - 1, n - 3) = (n - 1) * (n - 2)
  have hch2 : 2 * (n - 1).choose (n - 3) = (n - 1) * (n - 2) := by
    have hsym : (n - 1).choose (n - 3) = (n - 1).choose 2 := by
      rw [← Nat.choose_symm (show n - 3 ≤ n - 1 by omega)]
      congr 1; omega
    rw [hsym, Nat.choose_two_right]
    have heven : 2 ∣ (n - 1) * (n - 1 - 1) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
    have h1 := Nat.mul_div_cancel' heven
    have h2 : n - 1 - 1 = n - 2 := by omega
    rw [h2] at h1
    exact h1
  -- Combine everything via zify + linarith/ring
  have h2n6 : 2 * n - 6 = 2 * (n - 3) := by omega
  rw [h2n6]
  have hcomb : 2 * (n + (n - 1).choose (n - 3) +
      ∑ i ∈ Finset.Icc 1 (n - 3), (2 * n - i - 5)) =
      2 * (2 * n ^ 2 + 12 - 9 * n) + 2 := by
    have hpoly : 2 * n + (n - 1) * (n - 2) + (n - 3) * (3 * n - 8) =
        2 * (2 * n ^ 2 + 12 - 9 * n) + 2 := by
      have h9 : 9 * n ≤ 2 * n ^ 2 + 12 := by nlinarith
      zify [h9, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show 8 ≤ 3 * n by omega]
      ring
    linarith
  omega

private lemma centralBinom_step (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) =
      (2 * (2 * (m : ℚ) + 1)) * (((2 * m).choose m : ℕ) : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  rw [show 2 * m - m = m by omega] at h1
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h2
  have h1Q : (((2 * m).choose m : ℕ) : ℚ) * (m.factorial : ℚ) * (m.factorial : ℚ) =
      ((2 * m).factorial : ℚ) := by exact_mod_cast h1
  have h2Q : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) * ((m + 1).factorial : ℚ) *
      ((m + 1).factorial : ℚ) = ((2 * (m + 1)).factorial : ℚ) := by exact_mod_cast h2
  have hf1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((2 * (m + 1)).factorial : ℚ) =
      (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [hf1, hf2, ← h1Q] at h2Q
  push_cast
  have hcancel : (((m : ℚ) + 1) * (m.factorial : ℚ) * (m.factorial : ℚ)) *
      (((m : ℚ) + 1) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ)) =
      (((m : ℚ) + 1) * (m.factorial : ℚ) * (m.factorial : ℚ)) *
      (2 * (2 * (m : ℚ) + 1) * (((2 * m).choose m : ℕ) : ℚ)) := by linarith
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm1_ne hfac_ne) hfac_ne) hcancel

private lemma centralBinom_ratio (m : ℕ) :
    (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) =
      (2 * (2 * (m : ℚ) + 1)) / ((m : ℚ) + 1) * (((2 * m).choose m : ℕ) : ℚ) := by
  have h := centralBinom_step m
  have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast at h
  field_simp [hne]
  linarith

private lemma a_rat_formula (k : ℕ) (hk : 3 ≤ k) :
    (a k : ℚ) = (((2 * (k - 3)).choose (k - 3) : ℕ) : ℚ) +
      (((2 * (k - 2)).choose (k - 2) : ℕ) : ℚ) +
      (2 * (k : ℚ) ^ 2 - 9 * (k : ℚ) + 12) := by
  rw [a_closed_form k hk]
  have h9 : 9 * k ≤ 2 * k ^ 2 + 12 := by nlinarith
  push_cast [Nat.cast_sub h9]
  ring

theorem sol_aux :
    (∀ n : ℕ, 3 ≤ n →
      a n = (2 * (n - 3)).choose (n - 3) + (2 * (n - 2)).choose (n - 2) +
        (2 * n ^ 2 + 12 - 9 * n)) ∧
    (∀ n : ℕ, 8 ≤ n →
      (-(n : ℚ) + 2) * (a n : ℚ) + (7 * (n : ℚ) - 18) * (a (n - 1) : ℚ) +
      (-14 * (n : ℚ) + 42) * (a (n - 2) : ℚ) + (6 * (n : ℚ) - 4) * (a (n - 3) : ℚ) +
      (11 * (n : ℚ) - 90) * (a (n - 4) : ℚ) + (-13 * (n : ℚ) + 102) * (a (n - 5) : ℚ) +
      (4 * (n : ℚ) - 34) * (a (n - 6) : ℚ) = 0) := by
  refine ⟨a_closed_form, ?_⟩
  intro n hn
  by_cases hn8 : n = 8
  · subst hn8
    have h8 : a 8 = 1244 := by decide
    have h7 : a 7 = 369 := by decide
    have h6 : a 6 = 120 := by decide
    have h5 : a 5 = 43 := by decide
    have h4 : a 4 = 16 := by decide
    have h3 : a 3 = 6 := by decide
    have h2 : a 2 = 3 := by decide
    norm_num [h8, h7, h6, h5, h4, h3, h2]
  · have hn9 : 9 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have ha0 := a_rat_formula (m + 9) (by omega)
    have ha1 := a_rat_formula (m + 8) (by omega)
    have ha2 := a_rat_formula (m + 7) (by omega)
    have ha3 := a_rat_formula (m + 6) (by omega)
    have ha4 := a_rat_formula (m + 5) (by omega)
    have ha5 := a_rat_formula (m + 4) (by omega)
    have ha6 := a_rat_formula (m + 3) (by omega)
    have hsub1 : m + 9 - 1 = m + 8 := by omega
    have hsub2 : m + 9 - 2 = m + 7 := by omega
    have hsub3 : m + 9 - 3 = m + 6 := by omega
    have hsub4 : m + 9 - 4 = m + 5 := by omega
    have hsub5 : m + 9 - 5 = m + 4 := by omega
    have hsub6 : m + 9 - 6 = m + 3 := by omega
    rw [hsub1, hsub2, hsub3, hsub4, hsub5, hsub6, ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    simp only [show m + 9 - 3 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 7 - 3 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 6 - 3 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega]
    rw [centralBinom_ratio (m + 6), centralBinom_ratio (m + 5), centralBinom_ratio (m + 4),
      centralBinom_ratio (m + 3), centralBinom_ratio (m + 2), centralBinom_ratio (m + 1),
      centralBinom_ratio m]
    have hne1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hne3 : ((m : ℚ) + 3) ≠ 0 := by positivity
    have hne4 : ((m : ℚ) + 4) ≠ 0 := by positivity
    have hne5 : ((m : ℚ) + 5) ≠ 0 := by positivity
    have hne6 : ((m : ℚ) + 6) ≠ 0 := by positivity
    have hne7 : ((m : ℚ) + 7) ≠ 0 := by positivity
    push_cast
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]
    ring


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a274295_c2.main := OMA.P1.sol_aux
