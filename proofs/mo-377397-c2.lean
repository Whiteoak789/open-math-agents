import OMAStatements.S_mo_377397_c2
import Mathlib

namespace KloostermanC2

open OMA.S_mo_377397_c2

lemma U_succ (a b : ℤ) (x : ℕ) : partialSum a b (x + 1) = partialSum a b x + normalizedSum a b (x + 1) := by
  unfold partialSum
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma abel (a b : ℤ) (f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) : ∀ L, N ≤ L →
    ∑ n ∈ Finset.Icc N L, normalizedSum a b n * (f n : ℂ) =
      partialSum a b L * f L - partialSum a b (N - 1) * f N +
        ∑ n ∈ Finset.Ico N L, partialSum a b n * ((f n : ℂ) - f (n + 1)) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      add_tsub_cancel_right, U_succ]
    ring
  | succ L hNL ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hNL, U_succ]
    ring

end KloostermanC2

open OMA.S_mo_377397_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_377397_c2.main := by
  intro a b f M θ hf hf0 hM hU N L hN hNL
  rw [KloostermanC2.abel a b f N hN L hNL]
  have hd : ∀ n, 0 ≤ f n - f (n + 1) := fun n => sub_nonneg.2 (hf (Nat.le_succ n))
  have hUN : ‖partialSum a b (N - 1)‖ ≤ M * ((N : ℝ) - 1) ^ θ := by
    rcases Nat.lt_or_ge 1 N with h | h
    · have := hU (N - 1) (by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    · have : N - 1 = 0 := by omega
      rw [this]
      simp only [partialSum, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, norm_zero]
      have : ((N : ℝ) - 1) = 0 := by
        have : N = 1 := by omega
        subst this; simp
      rw [this]
      exact mul_nonneg hM (Real.rpow_nonneg le_rfl _)
  calc _ ≤ ‖partialSum a b L * (f L : ℂ)‖ + ‖partialSum a b (N - 1) * (f N : ℂ)‖ +
        ∑ n ∈ Finset.Ico N L, ‖partialSum a b n * ((f n : ℂ) - f (n + 1))‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    _ ≤ M * (L : ℝ) ^ θ * f L + M * ((N : ℝ) - 1) ^ θ * f N +
        ∑ n ∈ Finset.Ico N L, M * (n : ℝ) ^ θ * (f n - f (n + 1)) := by
        gcongr with n hn
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 L)]
          exact mul_le_mul_of_nonneg_right (hU L (by omega)) (hf0 L)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 N)]
          exact mul_le_mul_of_nonneg_right hUN (hf0 N)
        · have hn' := (Finset.mem_Ico.1 hn).1
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hd n)]
          exact mul_le_mul_of_nonneg_right (hU n (by omega)) (hd n)
    _ = _ := by simp only [Finset.mul_sum, mul_add, mul_assoc]
