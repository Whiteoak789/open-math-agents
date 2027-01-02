import OMAReductions.R_oeis_a051699_R1_H1_R1_H1_R1

-- Step oeis-a051699.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction oeis-a051699.R1.H1.R1.H1.R1
-- Credit: @Cube-Oakley
-- H4 := ∀ F D : ℕ → ℝ → ℝ,     (∀ t : ℝ, 0 < t → Tendsto (fun n => F n t) atTop (𝓝 (Real.exp (-(2*t))))) →     (∀ (n : ℕ) (x y : ℝ), 0 < x → x < y →       2*(y-x)*D n y ≤ F n x - F n y ∧ F n x - F n y ≤ 2*(y-x)*D n x) →     ∀ t : ℝ, 0 < t → Tendsto (fun n => D n t) atTop (𝓝 (Real.exp (-(2*t))))

open Filter
open scoped Topology

namespace SecantSlopeTransfer

/-- The secant slope of `exp (-2t)` over `[x, y]` lies between the endpoint values. -/
lemma secant_bounds (x y : ℝ) :
    2 * (y - x) * Real.exp (-(2 * y)) ≤ Real.exp (-(2 * x)) - Real.exp (-(2 * y)) ∧
    Real.exp (-(2 * x)) - Real.exp (-(2 * y)) ≤ 2 * (y - x) * Real.exp (-(2 * x)) := by
  have hx := Real.exp_pos (-(2 * x))
  have hy := Real.exp_pos (-(2 * y))
  have e1 : Real.exp (-(2 * y)) * Real.exp (2 * (y - x)) = Real.exp (-(2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(2 * x)) * Real.exp (-(2 * (y - x))) = Real.exp (-(2 * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have b1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (y - x))) hy.le
  have b2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * (y - x)))) hx.le
  rw [e1] at b1
  rw [e2] at b2
  constructor <;> linarith

lemma continuous_limit : Continuous fun t : ℝ => Real.exp (-(2 * t)) := by fun_prop

end SecantSlopeTransfer

open SecantSlopeTransfer

theorem OMA.solution : OMA.R_oeis_a051699_R1_H1_R1_H1_R1.H4 := by
  intro F D hF hD t ht
  have hc : Tendsto (fun t : ℝ => Real.exp (-(2 * t))) (𝓝 t) (𝓝 (Real.exp (-(2 * t)))) :=
    continuous_limit.tendsto t
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨c, hac, hct⟩ := exists_between ha
    have hev : ∀ᶠ y in 𝓝[>] t, c < Real.exp (-(2 * y)) ∧ t < y :=
      ((hc.eventually (lt_mem_nhds hct)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨y, hcy, hty⟩ := hev.exists
    have hpos : 0 < 2 * (y - t) := by linarith
    have hlim : a < (Real.exp (-(2 * t)) - Real.exp (-(2 * y))) / (2 * (y - t)) := by
      refine hac.trans (hcy.trans_le ?_)
      rw [le_div_iff₀ hpos, mul_comm _ (2 * _)]
      exact (secant_bounds t y).1
    have hs := ((hF t ht).sub (hF y (ht.trans hty))).div_const (2 * (y - t))
    filter_upwards [hs.eventually (lt_mem_nhds hlim)] with n hn
    refine hn.trans_le ?_
    rw [div_le_iff₀ hpos, mul_comm _ (2 * _)]
    exact (hD n t y ht hty).2
  · intro b hb
    obtain ⟨c, htc, hcb⟩ := exists_between hb
    have hev : ∀ᶠ x in 𝓝[<] t, Real.exp (-(2 * x)) < c ∧ 0 < x ∧ x < t :=
      ((hc.eventually (gt_mem_nhds htc)).filter_mono nhdsWithin_le_nhds).and
        (((lt_mem_nhds ht : ∀ᶠ x in 𝓝 t, 0 < x).filter_mono nhdsWithin_le_nhds).and
          self_mem_nhdsWithin)
    obtain ⟨x, hxc, hx, hxt⟩ := hev.exists
    have hpos : 0 < 2 * (t - x) := by linarith
    have hlim : (Real.exp (-(2 * x)) - Real.exp (-(2 * t))) / (2 * (t - x)) < b := by
      refine lt_of_le_of_lt ?_ (hxc.trans hcb)
      rw [div_le_iff₀ hpos, mul_comm _ (2 * _)]
      exact (secant_bounds x t).2
    have hs := ((hF x hx).sub (hF t ht)).div_const (2 * (t - x))
    filter_upwards [hs.eventually (gt_mem_nhds hlim)] with n hn
    refine lt_of_le_of_lt ?_ hn
    rw [le_div_iff₀ hpos, mul_comm _ (2 * _)]
    exact (hD n x t hx hxt).1
