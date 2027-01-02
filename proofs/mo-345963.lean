import OMAStatements.S_mo_345963

open OMA.S_mo_345963 Filter Function
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_345963.main := by
  rintro ⟨e, he, ht⟩
  let T (m : ℕ) (x : ℝ) : ℝ := (Real.exp^[m]) x
  have hge (m : ℕ) (x : ℝ) : x ≤ T m x := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [show T (m + 1) x = Real.exp (T m x) from iterate_succ_apply' ..]; linarith [Real.add_one_le_exp (T m x)]
  have hdbl (m : ℕ) : 2 * T m 2 ≤ T m 4 := by
    induction m with
    | zero => norm_num [T]
    | succ m ih =>
      simp only [T, iterate_succ_apply'] at ih ⊢
      have h := Real.exp_le_exp_of_le ih; rw [two_mul, Real.exp_add] at h
      have hc : 2 ≤ Real.exp ((Real.exp^[m]) 2) := by linarith [hge m 2, Real.add_one_le_exp ((Real.exp^[m]) 2)]
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (Real.exp_pos ((Real.exp^[m]) 2)).le]
  have hlog (m : ℕ) (x : ℝ) (h : T m 2 ≤ x) : 2 ≤ (Real.log^[m]) x := by
    induction m generalizing x with
    | zero => exact h
    | succ m ih =>
      rw [show T (m + 1) 2 = Real.exp (T m 2) from iterate_succ_apply' ..] at h
      rw [iterate_succ_apply]; exact ih _ (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((ht.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)).and
    (ht.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)))
  have hh := hk (k + 1) (by omega)
  let m := k + 1
  have h00 : coprimeMatrix 2 m (-2) 0 0 = T m 1 := by change (if Nat.Coprime 1 1 then _ else 0) = _; simp [T, Complex.one_cpow]
  have h01 : coprimeMatrix 2 m (-2) 0 1 = T m 1 := by change (if Nat.Coprime 1 2 then _ else 0) = _; simp [T, Complex.one_cpow]
  have h10 : coprimeMatrix 2 m (-2) 1 0 = T m 4 := by
    change (if Nat.Coprime 2 1 then (Real.exp^[m]) (1 / (2 : ℂ) ^ (-2 : ℂ)).re else 0) = _
    simp only [Nat.coprime_one_right, if_true, T, Complex.cpow_neg, Complex.cpow_two, one_div, inv_inv]
    congr 1; norm_num [pow_two, Complex.mul_re]
  have h11 : coprimeMatrix 2 m (-2) 1 1 = 0 := by change (if Nat.Coprime 2 2 then _ else 0) = 0; rw [if_neg (by decide)]
  obtain ⟨v, hv⟩ := (he m).exists_hasEigenvector
  have heq := hv.apply_eq_smul; rw [Matrix.toLin'_apply] at heq
  have e0 := congrFun heq (0 : Fin 2); have e1 := congrFun heq (1 : Fin 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at e0 e1
  have hv1 : v 1 ≠ 0 := fun hn => (Module.End.hasEigenvector_iff.1 hv).2 <| funext fun i => by
    have hv0 : v 0 = 0 := (mul_eq_zero.1 (by simpa [hn] using e1)).resolve_left (by linarith [hge m 4])
    fin_cases i <;> assumption
  let l := e m; let a := T m 1; let b := T m 4; let c := T m 2
  have hpoly : l ^ 2 - a * l - a * b = 0 := (mul_eq_zero.1 (show (l ^ 2 - a * l - a * b) * v 1 = 0 by
    linear_combination -b * e0 + (a - l) * e1)).resolve_right hv1
  have hlarge : c ≤ |l| := by
    have ha : 2 ≤ a := by rw [show a = Real.exp (T k 1) from iterate_succ_apply' ..]; linarith [hge k 1, Real.add_one_le_exp (T k 1)]
    have hc : 0 ≤ c := by linarith [hge m 2]
    have hac : a ≤ c := Real.exp_monotone.iterate m (by norm_num)
    have hb : c ^ 2 ≤ b := by
      rw [show c = Real.exp (T k 2) from iterate_succ_apply' .., show b = Real.exp (T k 4) from iterate_succ_apply' ..]
      have h := Real.exp_le_exp_of_le (hdbl k); rwa [two_mul, Real.exp_add, ← pow_two] at h
    by_contra! hlt
    have hs : l ^ 2 < c ^ 2 := by rw [sq_lt_sq, abs_of_nonneg hc]; exact hlt
    have hal : -(c * c) ≤ a * l := by
      linarith only [(mul_le_mul_of_nonneg_left ((neg_le_abs l).trans hlt.le) (by linarith)).trans (mul_le_mul_of_nonneg_right hac hc)]
    have hab : 2 * c ^ 2 ≤ a * b := (mul_le_mul_of_nonneg_right ha (sq_nonneg c)).trans (mul_le_mul_of_nonneg_left hb (by linarith))
    nlinarith
  have hne : l ≠ 0 := fun hz => by rw [hz, abs_zero] at hlarge; linarith [hge m 2]
  have hlogm := hlog m |l| hlarge
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [Real.sign_of_neg hn] at hh; linarith [hh.1]
  · rw [Real.sign_of_pos hp, one_mul] at hh; linarith [hh.2]
