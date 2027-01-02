import OMAStatements.S_mo_184228_c2
-- Problem: mo-184228-c2
-- Upstream: open-math-agents statements/mo-184228-c2.lean (declaration OMA.S_mo_184228_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Rewrite log(exp(-r^2/(2t))/(2 pi t)^(d/2)) with Real.log_div, Real.log_exp and Real.log_rpow to get the exact formula ||x-y||^2 + d t log(2 pi t). For the triangle defect take x = v, y = 0, z = -v with ||v|| = s = |C| + |K| + 1 (a scaled basis vector, using d >= 1): the defect is 4s^2 - 2s^2 - K > C. For the Varadhan limit, t log(2 pi t) = t log(2 pi) + t log t for t > 0, and t * log t is continuous with value 0 at 0 (Real.continuous_mul_log).
-/
namespace OMA.S_mo_184228_c2

open Filter Topology

theorem cost_eq (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (ht : 0 < t) :
    cost d t x y = ‖x - y‖ ^ 2 + (d : ℝ) * t * Real.log (2 * Real.pi * t) := by
  have hpos : 0 < 2 * Real.pi * t := by positivity
  unfold cost heat
  rw [Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hpos _).ne', Real.log_exp,
    Real.log_rpow hpos]
  field_simp
  ring

theorem sol_aux :
    ∀ (d : ℕ), 1 ≤ d →
      (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), 0 < t →
        cost d t x y = ‖x - y‖ ^ 2 + (d : ℝ) * t * Real.log (2 * Real.pi * t)) ∧
      (∀ (t : ℝ), 0 < t → ∀ C : ℝ, ∃ x y z : EuclideanSpace ℝ (Fin d),
        cost d t x z > cost d t x y + cost d t y z + C) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin d)),
        Tendsto (fun t => cost d t x y) (𝓝[>] 0) (𝓝 (‖x - y‖ ^ 2))) := by
  intro d hd
  refine ⟨fun t x y ht => cost_eq d t x y ht, ?_, ?_⟩
  · intro t ht C
    set K := (d : ℝ) * t * Real.log (2 * Real.pi * t)
    set s : ℝ := |C| + |K| + 1
    have hs : 0 ≤ s := by positivity
    set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ s
    have hv : ‖v‖ = s := by
      simp [v, abs_of_nonneg hs]
    refine ⟨v, 0, -v, ?_⟩
    rw [cost_eq d t _ _ ht, cost_eq d t _ _ ht, cost_eq d t _ _ ht]
    have h1 : v - -v = (2 : ℝ) • v := by rw [sub_neg_eq_add, two_smul]
    rw [h1, norm_smul, sub_zero, zero_sub, norm_neg, hv]
    have hC : C ≤ |C| := le_abs_self C
    have hK : K ≤ |K| := le_abs_self K
    have hs1 : 1 ≤ s := by simp only [s]; linarith [abs_nonneg C, abs_nonneg K]
    norm_num
    nlinarith
  · intro x y
    have hc : Continuous fun t : ℝ =>
        ‖x - y‖ ^ 2 + (d : ℝ) * (t * Real.log (2 * Real.pi) + t * Real.log t) := by
      have := Real.continuous_mul_log
      fun_prop
    have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [zero_mul, Real.log_zero, add_zero, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [cost_eq d t x y ht, Real.log_mul (by positivity) (ne_of_gt ht)]
    ring

end OMA.S_mo_184228_c2

theorem OMA.solution : type_of% @OMA.S_mo_184228_c2.main := OMA.S_mo_184228_c2.sol_aux
