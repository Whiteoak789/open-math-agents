import OMAReductions.R_wp_gnrs_conjecture_R2

-- Step wp-gnrs-conjecture.R2.H2: hypothesis H2 of reduction wp-gnrs-conjecture.R2
-- Credit: @Whiteoak789

open scoped BigOperators

theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R2.H2 := by
  intro a b ha hb
  dsimp only
  have mem1 : ∀ g : ℕ → ℝ, Memℓp g 1 ↔ Summable (fun n => ‖g n‖) := by
    intro g
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp
  have hdiv0 : ∀ k : ℕ, 2 * k / 2 = k := fun k => by omega
  have hdiv1 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
  let f : lp (fun _ : ℕ => ℝ) 1 → lp (fun _ : ℕ => ℝ) 1 → ℕ → ℝ :=
    fun x y n => if n % 2 = 0 then a * x (n / 2) else b * y (n / 2)
  have hf_mem : ∀ x y : lp (fun _ : ℕ => ℝ) 1, Memℓp (f x y) 1 := by
    intro x y
    rw [mem1]
    have hx : Summable (fun k => ‖f x y (2 * k)‖) := by
      have h0 : Summable (fun k => ‖a * x k‖) := by
        have := ((mem1 x).mp x.2).mul_left ‖a‖
        simpa only [norm_mul] using this
      simpa [f, hdiv0] using h0
    have hy : Summable (fun k => ‖f x y (2 * k + 1)‖) := by
      have h0 : Summable (fun k => ‖b * y k‖) := by
        have := ((mem1 y).mp y.2).mul_left ‖b‖
        simpa only [norm_mul] using this
      simpa [f, hdiv1] using h0
    exact (HasSum.even_add_odd (f := fun n => ‖f x y n‖) hx.hasSum hy.hasSum).summable
  refine ⟨fun x y => ⟨f x y, hf_mem x y⟩, ?_⟩
  intro x y z w
  have hnorm : ∀ u : lp (fun _ : ℕ => ℝ) 1, ‖u‖ = ∑' n, ‖u n‖ := by
    intro u
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp
  rw [hnorm, hnorm, hnorm]
  let g : ℕ → ℝ := fun n => if n % 2 = 0 then a * ‖(x - z) (n / 2)‖ else b * ‖(y - w) (n / 2)‖
  have hdiff : ∀ n, ‖((⟨f x y, hf_mem x y⟩ : lp (fun _ : ℕ => ℝ) 1) - ⟨f z w, hf_mem z w⟩) n‖ = g n := by
    intro n
    change ‖f x y n - f z w n‖ = g n
    dsimp only [f, g]
    split_ifs
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg ha]; rfl
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg hb]; rfl
  simp_rw [hdiff]
  have hg0 : ∀ k, g (2 * k) = a * ‖(x - z) k‖ := by
    intro k; dsimp only [g]; simp [hdiv0]
  have hg1 : ∀ k, g (2 * k + 1) = b * ‖(y - w) k‖ := by
    intro k; dsimp only [g]; simp [hdiv1]
  have hx : Summable (fun k => g (2 * k)) := by
    simp_rw [hg0]
    exact ((mem1 (x - z)).mp (x - z).2).mul_left a
  have hy : Summable (fun k => g (2 * k + 1)) := by
    simp_rw [hg1]
    exact ((mem1 (y - w)).mp (y - w).2).mul_left b
  rw [← tsum_even_add_odd hx hy]
  simp_rw [hg0, hg1, tsum_mul_left]
