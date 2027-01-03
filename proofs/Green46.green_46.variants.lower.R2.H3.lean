import OMAReductions.R_Green46_green_46_variants_lower_R2
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The random partition argument is due to @PanPapag (#35345), ported by @SystemSculpt (#47603).
Here the exponential moments of all deviations are derandomized one prime at a time. -/

section
open Finset Real Filter

namespace GreenPartition

theorem greedy {ι : Type} (T : Finset ι) (K : Finset ℕ) (c : ℕ → ℝ) (y : ι → ℕ → ℕ → ℝ)
    (hc : ∀ k ∈ K, 0 ≤ c k) (h1 : ∑ k ∈ K, c k = 1) (P : Finset ℕ)
    (hy : ∀ i ∈ T, ∀ p ∈ P, ∑ k ∈ K, c k * exp (y i p k) ≤ 1) :
    ∃ f : ℕ → ℕ, ∑ i ∈ T, exp (∑ p ∈ P, y i p (f p)) ≤ T.card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a P ha ih =>
    obtain ⟨f, hf⟩ := ih fun i hi p hp => hy i hi p (mem_insert_of_mem hp)
    let F k := ∑ i ∈ T, exp (∑ p ∈ P, y i p (f p)) * exp (y i a k)
    obtain ⟨k, -, hk⟩ := K.exists_min_image F (nonempty_of_sum_ne_zero (h1 ▸ one_ne_zero))
    refine ⟨Function.update f a k, le_trans ?_ hf⟩
    have e i : exp (∑ p ∈ insert a P, y i p (Function.update f a k p)) =
        exp (∑ p ∈ P, y i p (f p)) * exp (y i a k) := by
      rw [sum_insert ha, add_comm, exp_add, Function.update_self]
      congr 2
      exact sum_congr rfl fun p hp => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]
    simp_rw [e]
    calc F k = ∑ j ∈ K, c j * F k := by rw [← sum_mul, h1, one_mul]
      _ ≤ ∑ j ∈ K, c j * F j := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (hc j hj)
      _ = ∑ i ∈ T, exp (∑ p ∈ P, y i p (f p)) * ∑ j ∈ K, c j * exp (y i a j) := by
        simp_rw [F, mul_sum, mul_left_comm (c _)]
        exact sum_comm
      _ ≤ _ := sum_le_sum fun i hi =>
        mul_le_of_le_one_right (exp_pos _).le (hy i hi a (mem_insert_self _ _))

theorem margin : ∀ᶠ x : ℕ in atTop, 1 ≤ log (log (x : ℝ)) ∧
    5 * log (x : ℝ) * log (log (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ (1/10 : ℝ) := by
  have hg := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/10)).bound
    (by norm_num : (0:ℝ) < 1/5)
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hg, hl.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hl).eventually_ge_atTop 1]
    with x hx (hl : 1 ≤ log (x : ℝ)) (hu : 1 ≤ log (log (x : ℝ)))
  refine ⟨hu, ?_⟩
  rw [norm_of_nonneg (rpow_nonneg (by linarith) _), norm_of_nonneg (rpow_nonneg x.cast_nonneg _),
    rpow_ofNat] at hx
  have := pow_le_pow_left₀ (by linarith) (log_le_self (zero_le_one.trans hl)) 2
  nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans hl)]

end GreenPartition

open GreenPartition

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R2.H3 := by
  classical
  intro K hK
  filter_upwards [margin, eventually_ge_atTop 3] with x ⟨hu, hg⟩ hx
  dsimp only
  intro P V E w C m s hPx hC hCK hsize hw hprob hdegree hm hs ht
  set u := log (log (x:ℝ))
  set t := (x:ℝ)^(1/10 : ℝ)
  let a (p q : ℕ) := ∑ e ∈ (E p).filter (q ∈ ·), w p e
  have hx' : (3:ℝ) ≤ x := mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have ht0 : 0 < t := rpow_pos_of_pos hx0 _
  have hL : 1 ≤ log (x:ℝ) := (le_log_iff_exp_le hx0).2 (exp_one_lt_three.le.trans hx')
  have hux : u ≤ x := (log_le_self (by linarith)).trans (log_le_self hx0.le)
  have hPx' : (P.card : ℝ) ≤ x := mod_cast hPx
  have ha : ∀ p ∈ P, ∀ q, 0 ≤ a p q := fun p hp q =>
    sum_nonneg fun e he => (hw p hp).2 e (mem_filter.1 he).1
  have hrow : ∀ p ∈ P, ∑ q ∈ V, a p q ≤ x := fun p hp => by
    simp only [a, sum_filter]
    rw [sum_comm]
    calc _ ≤ ∑ e ∈ E p, (x:ℝ) * w p e := sum_le_sum fun e he => by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have : (V.filter (· ∈ e)).card ≤ e.card := card_le_card fun q hq => (mem_filter.1 hq).2
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 this).trans <| (hsize p hp e he).2.trans <|
            sqrt_le_iff.2 ⟨hx0.le, by nlinarith [log_le_self hx0.le]⟩) ((hw p hp).2 e he)
      _ = x := by rw [← mul_sum, (hw p hp).1, mul_one]
  have hV : (V.card : ℝ) ≤ x * x := by
    have := sum_le_sum (s := V) (f := fun _ => (1:ℝ)) (g := fun q => ∑ p ∈ P, a p q) fun q hq => by
      have h1 : 1 / u^2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hu)
      have h2 : -(1 / u^2) ≤ (∑ p ∈ P, a p q) - C := (abs_le.1 (hdegree q hq)).1
      linarith
    rw [sum_comm] at this
    have := this.trans (sum_le_sum hrow)
    simp at this
    exact this.trans (mul_le_mul_of_nonneg_right hPx' hx0.le)
  have hb : t * (x:ℝ)^(-3/5 : ℝ) = (x:ℝ)^(-1/2 : ℝ) := by rw [← rpow_add hx0]; norm_num
  have hb2 : ((x:ℝ)^(-1/2 : ℝ))^2 = (x:ℝ)⁻¹ := by
    rw [← rpow_mul_natCast hx0.le, ← rpow_neg_one]; norm_num
  let c := Function.update s 0 (1 - ∑ i ∈ Icc 1 m, s i)
  have h1 : ∑ k ∈ insert 0 (Icc 1 m), c k = 1 := by
    rw [sum_insert (by simp), sum_update_of_notMem (by simp)]; simp [c]
  obtain ⟨f, hf⟩ := greedy ((Icc 1 m ×ˢ V) ×ˢ ({1, -1} : Finset ℝ)) (insert 0 (Icc 1 m)) c
    (fun i p k => (if k = i.1.1 then i.2 * t * a p i.1.2 else 0) -
      s i.1.1 * (i.2 * t * a p i.1.2) - (x:ℝ)⁻¹)
    (fun k _ => by
      simp only [c, Function.update_apply]
      split_ifs
      exacts [sub_nonneg.2 ht, hs k]) h1 P (by
    rintro ⟨⟨j, q⟩, σ⟩ hi p hp
    simp only [mem_product, mem_insert, mem_singleton] at hi
    obtain ⟨⟨hj, hq⟩, hσ⟩ := hi
    have hj0 : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
    have hsj : s j ≤ 1 := (single_le_sum (fun i _ => hs i) hj).trans ht
    dsimp only
    set v := σ * t * a p q with hv
    have hv1 : |v| ≤ (x:ℝ)^(-1/2 : ℝ) := by
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [hv, abs_mul, abs_mul, this, one_mul, abs_of_pos ht0, abs_of_nonneg (ha p hp q), ← hb]
      exact mul_le_mul_of_nonneg_left (hprob p hp q hq) ht0.le
    have hv2 : v^2 ≤ (x:ℝ)⁻¹ := by
      rw [← hb2, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hv1 2
    have hexp := (abs_le.1 (abs_exp_sub_one_sub_id_le (hv1.trans
      (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))))).2
    have e k : exp ((if k = j then v else 0) - s j * v - (x:ℝ)⁻¹) =
        (1 + if k = j then exp v - 1 else 0) * exp (-(s j * v + (x:ℝ)⁻¹)) := by
      rw [sub_sub, sub_eq_add_neg, exp_add]
      split_ifs <;> simp
    simp_rw [e, ← mul_assoc, ← sum_mul, mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero,
      sum_ite_eq', h1, if_pos (mem_insert_of_mem hj), c, Function.update_of_ne hj0]
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _), add_comm]
    refine (add_one_le_exp _).trans (exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left (hexp.trans hv2) (hs j),
      mul_le_of_le_one_left (inv_nonneg.2 hx0.le) hsj])
  refine ⟨fun j => P.filter (f · = j), fun j _ => filter_subset _ _,
    fun j _ k _ h => disjoint_filter.2 fun p _ h1 h2 => h (h1.symm.trans h2), fun j hj q hq => ?_⟩
  have key : ∀ σ ∈ ({1, -1} : Finset ℝ),
      σ * ((∑ p ∈ P.filter (f · = j), a p q) - s j * ∑ p ∈ P, a p q) ≤ 1 / u^2 := fun σ hσ => by
    have h := (single_le_sum (fun i _ => (exp_pos _).le)
      (mk_mem_product (mk_mem_product hj hq) hσ)).trans hf
    have hT : (((Icc 1 m ×ˢ V) ×ˢ ({1, -1} : Finset ℝ)).card : ℝ) ≤ x^4 := by
      rw [card_product, card_product, card_pair (by norm_num), Nat.card_Icc, Nat.add_sub_cancel,
        show (x:ℝ)^4 = x * (x * x) * x by ring]
      push_cast
      exact mul_le_mul (mul_le_mul (hm.trans hux) hV (by positivity) hx0.le) (by linarith)
        zero_le_two (by positivity)
    simp only [sum_sub_distrib, ← sum_filter, ← mul_sum, sum_const, nsmul_eq_mul] at h
    have h := (le_log_iff_exp_le (by positivity)).2 (h.trans hT)
    rw [log_pow, Nat.cast_ofNat] at h
    have : (P.card : ℝ) * (x:ℝ)⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one hx0]
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ ht0
    nlinarith [mul_le_mul_of_nonneg_right (show t * (σ * ((∑ p ∈ P.filter (f · = j), a p q) -
      s j * ∑ p ∈ P, a p q)) ≤ 5 * log x by linarith) (sq_nonneg u)]
  exact abs_le.2 ⟨by linarith [key (-1) (by simp)], by linarith [key 1 (by simp)]⟩
end
