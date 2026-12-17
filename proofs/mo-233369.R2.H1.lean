import OMAReductions.R_mo_233369_R2

-- Step mo-233369.R2.H1: hypothesis H1 of reduction mo-233369.R2
-- Credit: @Whiteoak789

theorem OMA.solution : OMA.R_mo_233369_R2.H1 := by
  classical
  intro S _ A a hn hs hm ha hd x hx h0
  have hle : ∀ i j, A i j ≤ 1 := fun i j => by
    rw [← hm i]; exact (hs i).le_tsum j (fun k _ => hn i k)
  have hcol : ∀ j, Summable (fun i => |x i| * A i j) := fun j =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hn i j))
      (fun i => mul_le_of_le_one_right (abs_nonneg _) (hle i j)) hx
  have hcolx : ∀ j, Summable (fun i => x i * A i j) := fun j =>
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn _ j)] using hcol j)
  have key : ∀ j, 2 * (|x j| * A j j) ≤ ∑' i, |x i| * A i j := by
    intro j
    have e1 := (hcolx j).tsum_eq_add_tsum_ite j
    have e2 := (hcol j).tsum_eq_add_tsum_ite j
    rw [h0 j] at e1
    have hnf : ∀ i, ‖(if i = j then 0 else x i * A i j)‖ =
        (if i = j then 0 else |x i| * A i j) := fun i => by
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hn i j)]
    have hsi : Summable (fun i => if i = j then 0 else |x i| * A i j) :=
      (hcol j).of_nonneg_of_le
        (fun i => by split_ifs; exact le_refl _; exact mul_nonneg (abs_nonneg _) (hn i j))
        (fun i => by split_ifs; exact mul_nonneg (abs_nonneg _) (hn i j); exact le_refl _)
    have hb : |∑' i, (if i = j then 0 else x i * A i j)| ≤
        ∑' i, (if i = j then 0 else |x i| * A i j) := by
      have := norm_tsum_le_tsum_norm (f := fun i => if i = j then 0 else x i * A i j)
        (by simpa only [hnf] using hsi)
      simpa only [hnf, Real.norm_eq_abs] using this
    have : |x j * A j j| = |∑' i, (if i = j then 0 else x i * A i j)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [abs_mul, abs_of_nonneg (hn j j)] at this
    linarith
  have hrow : ∀ i, Summable (fun j => |x i| * A i j) := fun i => (hs i).mul_left _
  have hrowsum : ∀ i, ∑' j, |x i| * A i j = |x i| := fun i => by
    rw [tsum_mul_left, hm i, mul_one]
  have hprod : Summable (Function.uncurry fun i j => |x i| * A i j) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry fun i j => |x i| * A i j)
      (fun p => mul_nonneg (abs_nonneg _) (hn _ _))).mpr ⟨hrow, ?_⟩
    simpa only [Function.uncurry_apply_pair, hrowsum] using hx
  have hcomm : ∑' j, ∑' i, |x i| * A i j = ∑' i, |x i| := by
    rw [hprod.tsum_comm' hrow hcol]
    exact tsum_congr hrowsum
  have hcs : Summable (fun j => ∑' i, |x i| * A i j) := by
    have := hprod.prod_symm.prod
    simpa only [Function.uncurry_apply_pair, Prod.swap_prod_mk] using this
  have hdiag : Summable (fun j => 2 * (|x j| * A j j)) :=
    (Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hn j j))
      (fun j => mul_le_of_le_one_right (abs_nonneg _) (hle j j)) hx).mul_left 2
  have htot : ∑' j, 2 * (|x j| * A j j) ≤ ∑' j, |x j| := by
    rw [← hcomm]; exact Summable.tsum_le_tsum key hdiag hcs
  have hterm : Summable (fun j => 2 * (|x j| * A j j) - |x j|) := hdiag.sub hx
  have hnn : ∀ j, (2 * a - 1) * |x j| ≤ 2 * (|x j| * A j j) - |x j| := fun j => by
    nlinarith [hd j, abs_nonneg (x j)]
  have hsum0 : ∑' j, (2 * (|x j| * A j j) - |x j|) ≤ 0 := by
    rw [hdiag.tsum_sub hx]; linarith
  intro i
  have h1 : 2 * (|x i| * A i i) - |x i| ≤ ∑' j, (2 * (|x j| * A j j) - |x j|) :=
    hterm.le_tsum i (fun j _ => le_trans (mul_nonneg (by linarith) (abs_nonneg _)) (hnn j))
  have h2 := hnn i
  have h3 : (2 * a - 1) * |x i| ≤ 0 := by linarith
  have h4 : |x i| ≤ 0 := by
    by_contra hc; have hc := lt_of_not_ge hc
    have := mul_pos (show (0:ℝ) < 2 * a - 1 by linarith) hc
    linarith
  exact abs_nonpos_iff.mp h4
