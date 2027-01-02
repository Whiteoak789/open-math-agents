import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Cube-Oakley


-- Standard estimate for the contribution of proper prime powers to von Mangoldt sums:
-- psi(x) - theta(x) = O(sqrt x log x), due to Chebyshev.
-- https://en.wikipedia.org/wiki/Chebyshev_function

namespace CO287

open Finset Filter Real
open ArithmeticFunction hiding log id

noncomputable def g (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

noncomputable def w (N q : ℕ) : ℝ :=
  if (2 * q - 1).Prime ∧ q.Prime ∧ N ≤ 2 * q - 1 then log (2 * q - 1 : ℕ) * log q else 0

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by
  unfold g; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma sum_g_le (S : Finset ℕ) (M : ℕ) (hS : ∀ n ∈ S, n ≤ M) :
    ∑ n ∈ S, g n ≤ Chebyshev.psi M - Chebyshev.theta M := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  have h : ∑ n ∈ Ioc 0 M, (if ¬n.Prime then vonMangoldt n else 0) = ∑ n ∈ Icc 0 M, g n := by
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le M)]
    simp [g]
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Icc.mpr ⟨Nat.zero_le _, hS n hn⟩)
    (fun n _ _ => g_nonneg n)

lemma w_sum (N : ℕ) (hN : 4 ≤ N) :
    ∑ q ∈ Icc ((N + 1) / 2) N, w N q ≤
    ∑ p ∈ (Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then log p * log q else 0 := by
  rw [sum_comm]
  have h : ∀ q ∈ Icc ((N + 1) / 2) N, w N q ≤
      if q.Prime then ∑ p ∈ (Icc N (2 * N)).filter Nat.Prime,
        (if p + 1 = 2 * q then log p * log q else 0) else 0 := by
    intro q hq
    rw [mem_Icc] at hq
    unfold w
    split_ifs with h1 h2 h2
    · have hm : 2 * q - 1 ∈ (Icc N (2 * N)).filter Nat.Prime :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.2.2, by omega⟩, h1.1⟩
      refine le_trans ?_ (single_le_sum (f := fun p : ℕ =>
        (if p + 1 = 2 * q then log p * log q else 0)) (fun p _ => ?_) hm)
      · rw [if_pos (by omega)]
      · split_ifs
        · exact mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
        · exact le_rfl
    · exact absurd h1.2.1 h2
    · refine sum_nonneg fun p _ => ?_
      split_ifs
      · exact mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
      · exact le_rfl
    · exact le_rfl
  refine (sum_le_sum h).trans ?_
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  · intro q _ _
    refine sum_nonneg fun p _ => ?_
    split_ifs
    · exact mul_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
    · exact le_rfl

lemma lam_le {n M : ℕ} (h : n ≤ M) (hM : 1 ≤ M) : vonMangoldt n ≤ log M := by
  refine vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using log_natCast_nonneg M
  · exact log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)

lemma point (N q : ℕ) (hN : 4 ≤ N) (hq : q ∈ Icc ((N + 1) / 2) N) :
    vonMangoldt (2 * q - 1) * vonMangoldt q - w N q ≤
      log (2 * N : ℕ) * (g (2 * q - 1) + g q) +
        (if 2 * q - 1 < N then log (2 * N : ℕ) ^ 2 else 0) := by
  rw [mem_Icc] at hq
  set L := log (2 * N : ℕ)
  have hL : 0 ≤ L := log_natCast_nonneg _
  have a0 : 0 ≤ vonMangoldt (2 * q - 1) := vonMangoldt_nonneg
  have b0 : 0 ≤ vonMangoldt q := vonMangoldt_nonneg
  have a1 : vonMangoldt (2 * q - 1) ≤ L := lam_le (by omega) (by omega)
  have b1 : vonMangoldt q ≤ L := lam_le (by omega) (by omega)
  have g1 := g_nonneg (2 * q - 1)
  have g2 := g_nonneg q
  have e0 : 0 ≤ (if 2 * q - 1 < N then L ^ 2 else 0) := by split_ifs <;> positivity
  have f0 : 0 ≤ L * (g (2 * q - 1) + g q) := by positivity
  by_cases hp : (2 * q - 1).Prime
  · by_cases hqp : q.Prime
    · by_cases hlt : 2 * q - 1 < N
      · rw [if_pos hlt]
        unfold w
        rw [if_neg (fun h => absurd h.2.2 (not_le.mpr hlt))]
        nlinarith
      · unfold w
        rw [if_pos ⟨hp, hqp, not_lt.mp hlt⟩, vonMangoldt_apply_prime hp,
          vonMangoldt_apply_prime hqp]
        linarith
    · have : g q = vonMangoldt q := if_neg hqp
      unfold w
      rw [if_neg (fun h => hqp h.2.1)]
      rw [this] at f0 ⊢
      nlinarith
  · have : g (2 * q - 1) = vonMangoldt (2 * q - 1) := if_neg hp
    unfold w
    rw [if_neg (fun h => hp h.1)]
    rw [this] at f0 ⊢
    nlinarith

lemma total (N : ℕ) (hN : 4 ≤ N) :
    (∑ q ∈ Icc ((N + 1) / 2) N, vonMangoldt (2 * q - 1) * vonMangoldt q) -
      ∑ q ∈ Icc ((N + 1) / 2) N, w N q ≤
    2 * log (2 * N : ℕ) * (Chebyshev.psi (2 * N : ℕ) - Chebyshev.theta (2 * N : ℕ)) +
      log (2 * N : ℕ) ^ 2 := by
  rw [← sum_sub_distrib]
  refine (sum_le_sum fun q hq => point N q hN hq).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
  have hL : 0 ≤ log (2 * N : ℕ) := log_natCast_nonneg _
  have s1 : ∑ q ∈ Icc ((N + 1) / 2) N, g q ≤
      Chebyshev.psi (2 * N : ℕ) - Chebyshev.theta (2 * N : ℕ) :=
    sum_g_le _ _ (fun n hn => by rw [mem_Icc] at hn; omega)
  have s2 : ∑ q ∈ Icc ((N + 1) / 2) N, g (2 * q - 1) ≤
      Chebyshev.psi (2 * N : ℕ) - Chebyshev.theta (2 * N : ℕ) := by
    rw [← sum_image (f := g) (g := fun q => 2 * q - 1)]
    · refine sum_g_le _ _ (fun n hn => ?_)
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      rw [mem_Icc] at hq; omega
    · intro a ha b hb hab
      simp only [coe_Icc, Set.mem_Icc] at ha hb
      simp only at hab
      omega
  have s3 : ∑ q ∈ Icc ((N + 1) / 2) N, (if 2 * q - 1 < N then log (2 * N : ℕ) ^ 2 else 0) ≤
      log (2 * N : ℕ) ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((Icc ((N + 1) / 2) N).filter fun q => 2 * q - 1 < N).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      simp only [mem_filter, mem_Icc] at ha hb; omega
    have : (((Icc ((N + 1) / 2) N).filter fun q => 2 * q - 1 < N).card : ℝ) ≤ 1 := by
      exact_mod_cast this
    nlinarith [sq_nonneg (log (2 * N : ℕ))]
  have := mul_le_mul_of_nonneg_left (add_le_add s2 s1) hL
  linarith

lemma asym : ∀ᶠ N : ℕ in atTop,
    2 * log (2 * N : ℕ) * (Chebyshev.psi (2 * N : ℕ) - Chebyshev.theta (2 * N : ℕ)) +
      log (2 * N : ℕ) ^ 2 ≤ (N : ℝ) / 6 := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/60)
  have h2 : Tendsto (fun N : ℕ => ((2 * N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2 * n) tendsto_id)
  filter_upwards [h2.eventually h1, eventually_ge_atTop 4] with N hN h4
  set x : ℝ := ((2 * N : ℕ) : ℝ) with hx
  have hxN : x = 2 * N := by simp [hx]
  have h4' : (4:ℝ) ≤ N := by exact_mod_cast h4
  have hx1 : 1 ≤ x := by linarith
  rw [Real.rpow_two, ← sqrt_eq_rpow, norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg (sqrt_nonneg _)] at hN
  have d := Chebyshev.psi_sub_theta_le hx1
  have hl : 0 ≤ log x := log_nonneg hx1
  have hs : 1 ≤ sqrt x := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have hss : sqrt x * sqrt x = x := mul_self_sqrt (by linarith)
  have k1 := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2 * log x)
  have k2 : log x ^ 2 ≤ log x ^ 2 * sqrt x := le_mul_of_one_le_right (sq_nonneg _) hs
  have k3 := mul_le_mul_of_nonneg_right hN (sqrt_nonneg x)
  nlinarith

lemma main : ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ Finset.Icc ((N + 1) / 2) N,
      ArithmeticFunction.vonMangoldt (2 * q - 1) * ArithmeticFunction.vonMangoldt q) -
    (∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0) ≤ (N : ℝ) / 6 := by
  filter_upwards [asym, eventually_ge_atTop 4] with N h hN
  linarith [total N hN, w_sum N hN]

end CO287

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 :=
  CO287.main
