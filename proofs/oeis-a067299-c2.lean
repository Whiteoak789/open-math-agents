import OMAStatements.S_oeis_a067299_c2
-- Problem: oeis-a067299-c2
-- Upstream: open-math-agents statements/oeis-a067299-c2.lean (declaration OMA.S_oeis_a067299_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Second-order linear recurrence for C22(n) via an explicit Zeilberger/WZ telescoping certificate, yielding Mathar's recurrence for a(n) = C22(n+1) + C22(n) algebraically. -/
namespace OMA.P1
open OMA.S_oeis_a067299_c2

private def Fterm (k m : ℕ) : ℚ :=
  if m ≤ k then
    ((m : ℚ) + 1) * ((m : ℚ) + 2) * (((2 * k - m).choose (k - m) : ℕ) : ℚ) / 2 ^ (m + 1)
  else 0

private def Ssum (k : ℕ) : ℚ := ∑ m ∈ Finset.range (k + 1), Fterm k m

private lemma C22_succ_succ (k : ℕ) :
    C22 (k + 2) = (4 ^ (k + 1) : ℚ) / ((k : ℚ) + 1) * Ssum k := by
  change (4 ^ (k + 1) : ℚ) / ((k : ℚ) + 1) * _ = (4 ^ (k + 1) : ℚ) / ((k : ℚ) + 1) * _
  congr 1
  unfold Ssum
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp [Fterm, hmk]

private def Qpoly (k m : ℚ) : ℚ :=
  (4 * k - 2 * k ^ 2 - 2 * k ^ 3) * m +
  (-2 * k + 11 * k ^ 2 - 9 * k ^ 3) * m ^ 2 +
  (-14 * k + 24 * k ^ 2 - 10 * k ^ 3) * m ^ 3 +
  (-10 * k + 13 * k ^ 2 - 3 * k ^ 3) * m ^ 4 +
  (-2 * k + 2 * k ^ 2) * m ^ 5

private def Gterm (k m : ℕ) : ℚ :=
  if 1 ≤ m ∧ m ≤ k then
    Qpoly (k : ℚ) (m : ℚ) * ((2 * k - m - 3).factorial : ℚ) /
      ((k.factorial : ℚ) * ((k - m).factorial : ℚ) * (2 : ℚ) ^ m)
  else 0

private lemma choose_eq_fact (a b : ℕ) (h : b ≤ a) :
    ((a.choose b : ℕ) : ℚ) =
      (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have h1Q : ((a.choose b : ℕ) : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) =
      (a.factorial : ℚ) := by
    have : ((a.choose b : ℕ) : ℚ) * (b.factorial : ℚ) * ((a - b).factorial : ℚ) =
        (a.factorial : ℚ) := by exact_mod_cast h1
    linarith
  have hne : (b.factorial : ℚ) * ((a - b).factorial : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact eq_div_of_mul_eq hne h1Q

private lemma factorial_step (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
  have h1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [h1, Nat.factorial_succ]
  push_cast
  have h2 : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast h1.symm
  rw [h2]

private lemma factorial_drop2 (m : ℕ) (hm : 2 ≤ m) :
    (m.factorial : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m - 2).factorial : ℚ) := by
  rw [factorial_step m (by omega), factorial_step (m - 1) (by omega),
    Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring

private lemma factorial_drop3 (m : ℕ) (hm : 3 ≤ m) :
    (m.factorial : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m - 3).factorial : ℚ) := by
  rw [factorial_drop2 m (by omega), factorial_step (m - 2) (by omega),
    Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring

private lemma factorial_drop4 (m : ℕ) (hm : 4 ≤ m) :
    (m.factorial : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m - 4).factorial : ℚ) := by
  rw [factorial_drop3 m (by omega), factorial_step (m - 3) (by omega),
    Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring

private lemma wz_telescoping (k : ℕ) (hk : 3 ≤ k) (m : ℕ) (hm : m ≤ k) :
    2 * (k : ℚ) * ((k : ℚ) - 1) * Fterm k m -
      (7 * (k : ℚ) - 6) * ((k : ℚ) - 1) * Fterm (k - 1) m -
      (4 * (k : ℚ) + 2) * (k : ℚ) * Fterm (k - 2) m =
    Gterm k (m + 1) - Gterm k m := by
  have hfac_ne : ∀ r : ℕ, (r.factorial : ℚ) ≠ 0 :=
    fun r => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2_ne : ∀ r : ℕ, (2 : ℚ) ^ r ≠ 0 := fun r => pow_ne_zero r two_ne_zero
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((k : ℚ) - 1) ≠ 0 := by
    have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  by_cases hm0 : m = 0
  · subst hm0
    have hG0 : Gterm k 0 = 0 := by simp [Gterm]
    rw [hG0, sub_zero]
    simp only [Fterm, Gterm, Nat.zero_le, le_refl, zero_add, Nat.sub_zero, Nat.cast_zero,
      one_mul, pow_one, if_true, show 1 ≤ k by omega, and_self]
    rw [choose_eq_fact (2 * k) k (by omega), choose_eq_fact (2 * (k - 1)) (k - 1) (by omega),
      choose_eq_fact (2 * (k - 2)) (k - 2) (by omega)]
    rw [show 2 * k - k = k by omega, show 2 * (k - 1) - (k - 1) = k - 1 by omega,
      show 2 * (k - 2) - (k - 2) = k - 2 by omega, show 2 * k - 1 - 3 = 2 * k - 4 by omega,
      show 2 * (k - 2) = 2 * k - 4 by omega]
    have hf1 := factorial_drop4 (2 * k) (by omega)
    have hf2 : ((2 * (k - 1)).factorial : ℚ) =
        (2 * (k : ℚ) - 2) * (2 * (k : ℚ) - 3) * ((2 * k - 4).factorial : ℚ) := by
      rw [show 2 * (k - 1) = 2 * k - 2 by omega, factorial_drop2 (2 * k - 2) (by omega),
        show 2 * k - 2 - 2 = 2 * k - 4 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    have hfk := factorial_drop2 k (by omega)
    have hfk1 : ((k - 1).factorial : ℚ) = ((k : ℚ) - 1) * ((k - 2).factorial : ℚ) := by
      rw [factorial_step (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega,
        Nat.cast_sub (by omega)]; push_cast; ring
    rw [hf1, hf2, hfk, hfk1]
    unfold Qpoly
    push_cast
    field_simp [hfac_ne, hk0, hk1]
    ring
  · by_cases hmk : m = k
    · rcases hmk with rfl
      have hF1 : Fterm (m - 1) m = 0 := by simp [Fterm]; omega
      have hF2 : Fterm (m - 2) m = 0 := by simp [Fterm]; omega
      have hG1 : Gterm m (m + 1) = 0 := by simp [Gterm]
      rw [hF1, hF2, hG1]
      simp only [Fterm, Gterm, le_refl, if_true, Nat.sub_self, Nat.choose_zero_right,
        Nat.factorial_zero, Nat.cast_one, mul_one, mul_zero, sub_zero, zero_sub,
        show 1 ≤ m by omega, and_self, pow_succ]
      have hfm : ((2 * m - m - 3).factorial : ℚ) = ((m - 3).factorial : ℚ) := by
        congr 2; omega
      have hfk : (m.factorial : ℚ) =
          (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m - 3).factorial : ℚ) :=
        factorial_drop3 m hk
      rw [hfm, hfk]
      unfold Qpoly
      have hm2 : ((m : ℚ) - 2) ≠ 0 := by
        have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hk
        linarith
      field_simp [hfac_ne, h2_ne, hk0, hk1, hm2]
      ring
    · by_cases hmk1 : m = k - 1
      · rcases hmk1 with rfl
        have hm1 : 1 ≤ k - 1 := by omega
        have hF2 : Fterm (k - 2) (k - 1) = 0 := by simp [Fterm]; omega
        rw [hF2]
        simp only [Fterm, Gterm, show k - 1 ≤ k by omega, le_refl, hm1,
          show k - 1 + 1 = k by omega, show 1 ≤ k by omega, and_self, if_true,
          mul_zero, sub_zero, show k - (k - 1) = 1 by omega, Nat.sub_self,
          Nat.choose_zero_right, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
          mul_one, one_mul]
        rw [choose_eq_fact (2 * k - (k - 1)) 1 (by omega)]
        rw [show 2 * k - (k - 1) - 1 = k by omega, Nat.factorial_one, Nat.cast_one, one_mul]
        have hf1 : ((2 * k - (k - 1)).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
          rw [show 2 * k - (k - 1) = k + 1 by omega, Nat.factorial_succ]; push_cast; ring
        have hfk := factorial_drop3 k hk
        have hf_g0 : ((2 * k - (k - 1) - 3).factorial : ℚ) =
            ((k : ℚ) - 2) * ((k - 3).factorial : ℚ) := by
          rw [show 2 * k - (k - 1) - 3 = k - 2 by omega, factorial_step (k - 2) (by omega),
            show k - 2 - 1 = k - 3 by omega, Nat.cast_sub (by omega)]; push_cast; ring
        have hf_g1 : 2 * k - k - 3 = k - 3 := by omega
        have hpow : (2 : ℚ) ^ k = (2 : ℚ) * (2 : ℚ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hf1, hf_g0, hf_g1, hpow, hfk]
        have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]
        unfold Qpoly
        have hk2 : ((k : ℚ) - 2) ≠ 0 := by
          have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
          linarith
        field_simp [hfac_ne, h2_ne, hk0, hk1, hk2]
        ring
      · -- Interior case: 1 ≤ m ≤ k - 2
        have hm1 : 1 ≤ m := by omega
        have hm2 : m ≤ k - 2 := by omega
        have hm_k1 : m ≤ k - 1 := by omega
        have hm1_k : m + 1 ≤ k := by omega
        simp only [Fterm, Gterm, hm, hm_k1, hm2, hm1, hm1_k, Nat.succ_le_succ (Nat.zero_le m),
          and_self, if_true]
        rw [choose_eq_fact (2 * k - m) (k - m) (by omega),
          choose_eq_fact (2 * (k - 1) - m) (k - 1 - m) (by omega),
          choose_eq_fact (2 * (k - 2) - m) (k - 2 - m) (by omega)]
        rw [show 2 * k - m - (k - m) = k by omega,
          show 2 * (k - 1) - m - (k - 1 - m) = k - 1 by omega,
          show 2 * (k - 2) - m - (k - 2 - m) = k - 2 by omega]
        have hf_a : ((2 * k - m).factorial : ℚ) =
            (2 * (k : ℚ) - (m : ℚ)) * (2 * (k : ℚ) - (m : ℚ) - 1) *
            (2 * (k : ℚ) - (m : ℚ) - 2) * (2 * (k : ℚ) - (m : ℚ) - 3) *
            ((2 * k - m - 4).factorial : ℚ) := by
          rw [factorial_drop4 (2 * k - m) (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        have hf_b : ((2 * (k - 1) - m).factorial : ℚ) =
            (2 * (k : ℚ) - (m : ℚ) - 2) * (2 * (k : ℚ) - (m : ℚ) - 3) *
            ((2 * k - m - 4).factorial : ℚ) := by
          rw [show 2 * (k - 1) - m = 2 * k - m - 2 by omega,
            factorial_drop2 (2 * k - m - 2) (by omega),
            show 2 * k - m - 2 - 2 = 2 * k - m - 4 by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        have hf_c : 2 * (k - 2) - m = 2 * k - m - 4 := by omega
        have hf_g1 : 2 * k - (m + 1) - 3 = 2 * k - m - 4 := by omega
        have hf_g0 : ((2 * k - m - 3).factorial : ℚ) =
            (2 * (k : ℚ) - (m : ℚ) - 3) * ((2 * k - m - 4).factorial : ℚ) := by
          rw [factorial_step (2 * k - m - 3) (by omega),
            show 2 * k - m - 3 - 1 = 2 * k - m - 4 by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        have hfk := factorial_drop2 k (by omega)
        have hfk1 : ((k - 1).factorial : ℚ) = ((k : ℚ) - 1) * ((k - 2).factorial : ℚ) := by
          rw [factorial_step (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega,
            Nat.cast_sub (by omega)]; push_cast; ring
        have hfkm : ((k - m).factorial : ℚ) =
            ((k : ℚ) - (m : ℚ)) * ((k : ℚ) - (m : ℚ) - 1) * ((k - m - 2).factorial : ℚ) := by
          rw [factorial_drop2 (k - m) (by omega), Nat.cast_sub (by omega)]
        have hfkm1 : ((k - 1 - m).factorial : ℚ) =
            ((k : ℚ) - (m : ℚ) - 1) * ((k - m - 2).factorial : ℚ) := by
          rw [show k - 1 - m = k - m - 1 by omega, factorial_step (k - m - 1) (by omega),
            show k - m - 1 - 1 = k - m - 2 by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hfkm2 : k - 2 - m = k - m - 2 := by omega
        have hfkm1' : k - (m + 1) = k - 1 - m := by omega
        rw [hf_a, hf_b, hf_c, hf_g1, hf_g0, hfkm1', hfk, hfk1, hfkm, hfkm1, hfkm2, pow_succ]
        unfold Qpoly
        have hkm0 : ((k : ℚ) - (m : ℚ)) ≠ 0 := by
          have : (m : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast (show m + 2 ≤ k by omega)
          linarith
        have hkm1 : ((k : ℚ) - (m : ℚ) - 1) ≠ 0 := by
          have : (m : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast (show m + 2 ≤ k by omega)
          linarith
        push_cast
        field_simp [hfac_ne, h2_ne, hk0, hk1, hkm0, hkm1]
        ring

private lemma Ssum_rec (k : ℕ) (hk : 2 ≤ k) :
    2 * (k : ℚ) * ((k : ℚ) - 1) * Ssum k -
      (7 * (k : ℚ) - 6) * ((k : ℚ) - 1) * Ssum (k - 1) -
      (4 * (k : ℚ) + 2) * (k : ℚ) * Ssum (k - 2) = 0 := by
  by_cases hk2 : k = 2
  · subst hk2
    unfold Ssum Fterm
    norm_num [Finset.sum_range_succ, Nat.choose]
  · have hk3 : 3 ≤ k := by omega
    have hS1 : Ssum (k - 1) = ∑ m ∈ Finset.range (k + 1), Fterm (k - 1) m := by
      unfold Ssum
      have h1 : k + 1 = ((k - 1) + 1) + 1 := by omega
      conv_rhs => rw [h1, Finset.sum_range_succ]
      have hz : Fterm (k - 1) ((k - 1) + 1) = 0 := by simp [Fterm]
      rw [hz, add_zero]
    have hS2 : Ssum (k - 2) = ∑ m ∈ Finset.range (k + 1), Fterm (k - 2) m := by
      unfold Ssum
      have h1 : k + 1 = (((k - 2) + 1) + 1) + 1 := by omega
      conv_rhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
      have hz1 : Fterm (k - 2) ((k - 2) + 1) = 0 := by simp [Fterm]
      have hz2 : Fterm (k - 2) (((k - 2) + 1) + 1) = 0 := by simp [Fterm]
      rw [hz1, hz2, add_zero, add_zero]
    unfold Ssum at hS1 hS2 ⊢
    rw [hS1, hS2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsum :
        ∑ m ∈ Finset.range (k + 1),
          (2 * (k : ℚ) * ((k : ℚ) - 1) * Fterm k m -
            (7 * (k : ℚ) - 6) * ((k : ℚ) - 1) * Fterm (k - 1) m -
            (4 * (k : ℚ) + 2) * (k : ℚ) * Fterm (k - 2) m) =
        ∑ m ∈ Finset.range (k + 1), (Gterm k (m + 1) - Gterm k m) :=
      Finset.sum_congr rfl fun m hm =>
        wz_telescoping k hk3 m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [hsum, Finset.sum_range_sub (fun m => Gterm k m) (k + 1)]
    have hg0 : Gterm k 0 = 0 := by simp [Gterm]
    have hgk1 : Gterm k (k + 1) = 0 := by simp [Gterm]
    rw [hg0, hgk1, sub_zero]

private lemma C22_rec (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℚ) - 1) * C22 n = (14 * (n : ℚ) - 40) * C22 (n - 1) + (32 * (n : ℚ) - 48) * C22 (n - 2) := by
  by_cases hn2 : n = 2
  · subst hn2; norm_num [C22, Finset.sum_range_succ, Nat.choose]
  · by_cases hn3 : n = 3
    · subst hn3; norm_num [C22, Finset.sum_range_succ, Nat.choose]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have h0 := C22_succ_succ k
      have h1 : C22 (k + 2 - 1) = (4 ^ k : ℚ) / (k : ℚ) * Ssum (k - 1) := by
        rw [show k + 2 - 1 = (k - 1) + 2 by omega, C22_succ_succ (k - 1)]
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1, Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : C22 (k + 2 - 2) = (4 ^ (k - 1) : ℚ) / ((k : ℚ) - 1) * Ssum (k - 2) := by
        rw [show k + 2 - 2 = (k - 2) + 2 by omega, C22_succ_succ (k - 2)]
        have hk1 : k - 2 + 1 = k - 1 := by omega
        rw [hk1, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h0, h1, h2]
      have hrec := Ssum_rec k hk2
      have hpow1 : (4 : ℚ) ^ (k + 1) = 16 * (4 : ℚ) ^ (k - 1) := by
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
      have hpow2 : (4 : ℚ) ^ k = 4 * (4 : ℚ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpow1, hpow2]
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 : ((k : ℚ) - 1) ≠ 0 := by
        have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        linarith
      have hkp1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hk0, hk1, hkp1]
      linear_combination 8 * ((k : ℚ) + 1) * hrec

private lemma a_eq_C22_add (n : ℕ) : a n = C22 (n + 1) + C22 n := by
  unfold a T
  rw [if_pos (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  simp [C22, add_comm]

/-- R. J. Mathar's recurrence for A067299, for `n ≥ 2`. -/
theorem sol_aux : ∀ n : ℕ, 2 ≤ n →
    (17 * (n : ℚ) ^ 2 - 7 * (n : ℚ)) * a n
      + (-238 * (n : ℚ) ^ 2 + 540 * (n : ℚ) - 192) * a (n - 1)
      + (-544 * (n : ℚ) ^ 2 + 496 * (n : ℚ) + 480) * a (n - 2) = 0 := by
  intro n hn
  rw [a_eq_C22_add n, a_eq_C22_add (n - 1), a_eq_C22_add (n - 2)]
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  rw [h1, h2]
  have hrec1 := C22_rec (n + 1) (by omega)
  have hrec0 := C22_rec n hn
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at hrec1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hC1 : C22 (n + 1) =
      ((14 * ((n : ℚ) + 1) - 40) * C22 n + (32 * ((n : ℚ) + 1) - 48) * C22 (n - 1)) / (n : ℚ) := by
    push_cast at hrec1
    exact eq_div_of_mul_eq hn0 (by linarith)
  have hC0 : C22 n =
      ((14 * (n : ℚ) - 40) * C22 (n - 1) + (32 * (n : ℚ) - 48) * C22 (n - 2)) / ((n : ℚ) - 1) :=
    eq_div_of_mul_eq hn1 (by linarith)
  rw [hC1, hC0]
  field_simp [hn0, hn1]
  ring


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a067299_c2.main := OMA.P1.sol_aux
