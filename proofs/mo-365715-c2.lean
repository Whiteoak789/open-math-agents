import OMAStatements.S_mo_365715_c2
import Mathlib

namespace W5_365715
open OMA.S_mo_365715_c2
open scoped NNReal

theorem exponent {s : ℝ} (hs : 1 ≤ s) :
    0 < Real.log 2 / Real.log (3 * s ^ 2) ∧ Real.log 2 / Real.log (3 * s ^ 2) ≤ 1 ∧
      (3 * s ^ 2) ^ (Real.log 2 / Real.log (3 * s ^ 2)) = 2 := by
  have h3 : 3 ≤ 3 * s ^ 2 := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log (3 * s ^ 2) := Real.log_le_log (by norm_num) (by linarith)
  have hl3 : 0 < Real.log (3 * s ^ 2) := hl2.trans_le hl
  refine ⟨div_pos hl2 hl3, (div_le_one hl3).2 hl, ?_⟩
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hl3.ne', Real.exp_log (by norm_num)]

theorem part1 (X : Type) (d : X → X → ℝ) (s : ℝ) (hs : 1 ≤ s) (hd : IsBMetric d s) :
      0 < Real.log 2 / Real.log (3 * s ^ 2) ∧ Real.log 2 / Real.log (3 * s ^ 2) ≤ 1 ∧
      ∃ ρ : X → X → ℝ, IsBMetric ρ 1 ∧
        (∀ x y, ρ x y ≤ d x y ^ (Real.log 2 / Real.log (3 * s ^ 2)) ∧
          d x y ^ (Real.log 2 / Real.log (3 * s ^ 2)) ≤ 2 * ρ x y) ∧
        ∀ T : X → X, IsContraction d T → ∃ k : ℕ, 0 < k ∧ IsContraction ρ T^[k] := by
  obtain ⟨hp0, hp1, hp2⟩ := exponent hs
  refine ⟨hp0, hp1, ?_⟩
  generalize Real.log 2 / Real.log (3 * s ^ 2) = p at hp0 hp1 hp2
  let e : X → X → ℝ≥0 := fun x y => ⟨d x y ^ p, Real.rpow_nonneg (hd.nonneg x y) p⟩
  have hself : ∀ x, e x x = 0 := fun x => by
    apply NNReal.coe_injective
    show d x x ^ p = 0
    rw [(hd.eq_zero_iff x x).2 rfl, Real.zero_rpow hp0.ne']
  have hcomm : ∀ x y, e x y = e y x := fun x y => by
    apply NNReal.coe_injective
    show d x y ^ p = d y x ^ p
    rw [hd.symm]
  have h4 : ∀ a b c f, e a f ≤ 2 * max (e a b) (max (e b c) (e c f)) := by
    intro a b c f
    set M := max (d a b) (max (d b c) (d c f)) with hM
    have hab : d a b ≤ M := le_max_left _ _
    have hbc : d b c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hcf : d c f ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM0 : 0 ≤ M := (hd.nonneg a b).trans hab
    have h1 : d a f ≤ 3 * s ^ 2 * M := by
      have h1 := hd.relaxed_triangle a b f
      have h2 := hd.relaxed_triangle b c f
      have h3 : d b f ≤ s * (M + M) := h2.trans (by gcongr)
      have h5 : d a f ≤ s * (M + s * (M + M)) := h1.trans (by gcongr)
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ s - 1)) hM0]
    have hMe : M ^ p ≤ max (d a b ^ p) (max (d b c ^ p) (d c f ^ p)) := by
      rcases max_choice (d a b) (max (d b c) (d c f)) with h | h
      · rw [hM, h]; exact le_max_left _ _
      · rcases max_choice (d b c) (d c f) with h' | h'
        · rw [hM, h, h']; exact (le_max_left _ _).trans (le_max_right _ _)
        · rw [hM, h, h']; exact (le_max_right _ _).trans (le_max_right _ _)
    rw [← NNReal.coe_le_coe]
    push_cast
    show d a f ^ p ≤ 2 * max (d a b ^ p) (max (d b c ^ p) (d c f ^ p))
    calc d a f ^ p ≤ (3 * s ^ 2 * M) ^ p := Real.rpow_le_rpow (hd.nonneg _ _) h1 hp0.le
      _ = 2 * M ^ p := by rw [Real.mul_rpow (by positivity) hM0, hp2]
      _ ≤ _ := by gcongr
  let m : PseudoMetricSpace X := PseudoMetricSpace.ofPreNNDist e hself hcomm
  have hle : ∀ x y, m.dist x y ≤ d x y ^ p := PseudoMetricSpace.dist_ofPreNNDist_le e hself hcomm
  have hge : ∀ x y, d x y ^ p ≤ 2 * m.dist x y :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist e hself hcomm h4
  have hnn : ∀ x y, 0 ≤ m.dist x y := fun x y => @dist_nonneg X m x y
  refine ⟨m.dist, ⟨hnn, fun x y => ⟨fun h => ?_, fun h => ?_⟩, m.dist_comm,
    fun x y z => by rw [one_mul]; exact m.dist_triangle x y z⟩, fun x y => ⟨hle x y, hge x y⟩, ?_⟩
  · have h1 := hge x y
    rw [h, mul_zero] at h1
    have h2 := le_antisymm h1 (Real.rpow_nonneg (hd.nonneg x y) p)
    exact (hd.eq_zero_iff x y).1 ((Real.rpow_eq_zero (hd.nonneg x y) hp0.ne').1 h2)
  · subst h; exact m.dist_self x
  · rintro T ⟨q, hq0, hq1, hT⟩
    have hqp0 : 0 ≤ q ^ p := Real.rpow_nonneg hq0 p
    have hqp1 : q ^ p < 1 := Real.rpow_lt_one hq0 hq1 hp0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1 / 2) hqp1
    have hn' : (q ^ p) ^ (n + 1) < 1 / 2 :=
      (pow_le_pow_of_le_one hqp0 hqp1.le (Nat.le_succ n)).trans_lt hn
    have hit : ∀ k x y, d (T^[k] x) (T^[k] y) ≤ q ^ k * d x y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        calc _ ≤ q * d (T^[k] x) (T^[k] y) := hT _ _
          _ ≤ q * (q ^ k * d x y) := by gcongr; exact ih x y
          _ = _ := by ring
    refine ⟨n + 1, n.succ_pos, 2 * (q ^ p) ^ (n + 1), by positivity, by linarith, fun x y => ?_⟩
    calc _ ≤ d (T^[n+1] x) (T^[n+1] y) ^ p := hle _ _
      _ ≤ (q ^ (n + 1) * d x y) ^ p := Real.rpow_le_rpow (hd.nonneg _ _) (hit _ _ _) hp0.le
      _ = (q ^ p) ^ (n + 1) * d x y ^ p := by
        rw [Real.mul_rpow (by positivity) (hd.nonneg _ _), ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hq0, ← Real.rpow_mul hq0, mul_comm p]
      _ ≤ (q ^ p) ^ (n + 1) * (2 * m.dist x y) := by gcongr; exact hge x y
      _ = _ := by ring

theorem part2 (X : Type) [MetricSpace X] (r : ℝ) (hr : 1 ≤ r) :
    IsBMetric (fun x y : X => dist x y ^ r) (2 ^ (r - 1)) := by
  have hr0 : r ≠ 0 := by linarith
  refine ⟨fun x y => by positivity, fun x y => ?_, fun x y => by simp only [dist_comm], ?_⟩
  · rw [Real.rpow_eq_zero dist_nonneg hr0, dist_eq_zero]
  · intro x y z
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow (nndist x y) (nndist y z) hr
    have h' : (dist x y + dist y z) ^ r ≤ 2 ^ (r - 1) * (dist x y ^ r + dist y z ^ r) := by
      exact_mod_cast h
    exact (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) (by linarith)).trans h'

theorem part3 (r s : ℝ) (_ : 1 ≤ r) (h : IsBMetric (fun x y : ℝ => |x - y| ^ r) s) :
    2 ^ (r - 1) ≤ s := by
  have h1 := h.relaxed_triangle 0 1 2
  norm_num at h1
  rw [Real.rpow_sub_one (by norm_num)]
  linarith

end W5_365715

theorem OMA.solution : type_of% @OMA.S_mo_365715_c2.main :=
  ⟨W5_365715.part1, W5_365715.part2, W5_365715.part3⟩
