import OMAReductions.R_oeis_a152483_R2_H2_R1

-- OEIS A152483, https://oeis.org/A152483.
-- Keep the zero-sum pairs in the full character sum. Erasing any two
-- frequencies costs at most twice the squared size of the set.
open Finset OMA.S_oeis_a152483

private def bag (n : ℕ) : Finset ℕ :=
  (range n).filter (fun a => 0 < a ∧ a % 2 = 1 ∧ a.primeFactorsList.length = 2)

private def hits (n : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A, if a + b = n then 1 else 0

set_option maxHeartbeats 3000000 in
private lemma small : ∀ i : Fin 100, 0 < i.val → i.val % 2 = 0 →
    i.val ∉ ({2, 4, 6, 8, 10, 12, 14, 16, 20, 22, 26, 28, 32, 38, 52, 62} : Finset ℕ) →
    (bag i.val).card ^ 2 < 2 * i.val * hits i.val (bag i.val) := by
  decide +kernel

private noncomputable def wave (n m t : ℕ) : ℝ := Real.cos (2 * Real.pi * t * m / n)

private lemma full (n m : ℕ) (hn : 0 < n) :
    (n : ℝ) * (if m = n then 1 else 0) ≤ ∑ t ∈ range n, wave n m t := by
  by_cases hm : m = n
  · subst m
    have hw (t : ℕ) : wave n n t = 1 := by
      unfold wave
      rw [mul_div_cancel_right₀ _ (show (n : ℝ) ≠ 0 by positivity), mul_comm, Real.cos_nat_mul_two_pi]
    simp [hw]
  rw [if_neg hm, mul_zero]
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m / n)
  have hz : z ^ n = 1 := by
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold z
    rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * Complex.I * m / n) =
      m * (2 * Real.pi * Complex.I) by field_simp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hw (t : ℕ) : wave n m t = (z ^ t).re := by
    unfold wave z
    rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 2
    ring
  simp_rw [hw]
  rw [← Complex.re_sum]
  by_cases h : z = 1
  · simp [h]
  have hsum : ∑ t ∈ range n, z ^ t = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul z n).trans (sub_eq_zero.mpr hz))).resolve_right (sub_ne_zero.mpr h)
  simp [hsum]

private lemma erase_one (S : Finset ℕ) (n m r : ℕ) :
    ∑ t ∈ S, wave n m t ≤ (∑ t ∈ S.erase r, wave n m t) + 1 := by
  by_cases hr : r ∈ S
  · rw [← sum_erase_add S (wave n m) hr]
    exact add_le_add_right (Real.cos_le_one _) _
  · rw [erase_eq_of_notMem hr]
    linarith

private lemma estimate (n : ℕ) (hn : 0 < n) (A : Finset ℕ) :
    (n : ℝ) * hits n A - 2 * (A.card : ℝ)^2 ≤
      ∑ t ∈ ((range n).erase 0).erase (n/2),
        ∑ a ∈ A, ∑ b ∈ A, Real.cos (2 * Real.pi * (t : ℝ) * (a + (b : ℝ)) / n) := by
  let S := ((range n).erase 0).erase (n/2)
  have one (a b : ℕ) :
      (n : ℝ) * (if a+b = n then 1 else 0) - 2 ≤ ∑ t ∈ S, wave n (a+b) t := by
    unfold S
    linarith only [full n (a+b) hn, erase_one (range n) n (a+b) 0,
      erase_one ((range n).erase 0) n (a+b) (n/2)]
  have total := sum_le_sum (s := A) (fun a _ => sum_le_sum (s := A) (fun b _ => one a b))
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at total
  rw [sum_comm]
  unfold hits
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [show 2 * (A.card : ℝ)^2 = (A.card : ℝ) * (A.card * 2) by ring]
  refine total.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [S, wave, Nat.cast_add]

theorem OMA.solution : OMA.R_oeis_a152483_R2_H2_R1.H1 := by
  intro n hn hsmall he hne A hA
  have heq : A = bag n := by
    ext a
    rw [hA]
    simp only [bag, mem_filter, mem_range, IsOddSemiprime, Nat.odd_iff]
    tauto
  have bound : A.card ^ 2 < 2 * n * hits n A := by
    rw [heq]
    apply small ⟨n,hsmall⟩ hn (Nat.even_iff.mp he)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_insert, mem_singleton] using hne
  have cast : (A.card : ℝ)^2 < 2 * n * (hits n A : ℝ) := by exact_mod_cast bound
  exact lt_of_lt_of_le (by linarith only [cast]) (estimate n hn A)
