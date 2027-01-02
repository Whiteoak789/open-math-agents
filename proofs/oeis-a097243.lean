import OMAStatements.S_oeis_a097243
import Mathlib

namespace OMA.A097243

open Complex ModularForm Polynomial Filter Topology Function OMA.S_oeis_a097243

noncomputable def g (N : ℕ) : ℕ[X] := ∏ n ∈ Finset.Icc 1 N, ((1 + X ^ n) * (1 + X ^ (2 * n))) ^ 8

lemma g_succ (N : ℕ) : ∃ h : ℕ[X], g (N+1) = g N + X ^ (N+1) * h := by
  have key (x : ℕ[X]) : ∃ h, ((1 + x) * (1 + x ^ 2)) ^ 8 = 1 + x * h := by
    refine ⟨(1 + x + x ^ 2) * ∑ i ∈ Finset.range 8, (x * (1 + x + x ^ 2) + 1) ^ i, ?_⟩
    rw [show (1 + x) * (1 + x ^ 2) = x * (1 + x + x ^ 2) + 1 by ring, ← geom_sum_mul_add]
    ring
  obtain ⟨h, hh⟩ := key (X ^ (N+1))
  refine ⟨g N * h, ?_⟩
  rw [g, Finset.prod_Icc_succ_top (by omega), ← g, pow_mul', hh]
  ring

lemma mono (j : ℕ) : Monotone fun N => (g N).coeff j :=
  monotone_nat_of_le_succ fun N => by
    obtain ⟨h, hh⟩ := g_succ N
    simp [hh]

lemma coeff_stable (N j : ℕ) (h : j ≤ N) : (g N).coeff j = (g j).coeff j := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    obtain ⟨h, hh⟩ := g_succ N
    rw [hh, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero, ih]

lemma lim : Tendsto (fun N => aeval (Real.exp (-Real.pi)) (g N)) atTop
    (𝓝 (1 / (16 * Real.exp (-Real.pi)))) := by
  set t := Real.exp (-Real.pi) with ht
  have t0 : 0 < t := Real.exp_pos _
  have q : Periodic.qParam 1 (I/2) = t := by
    rw [ht, Periodic.qParam, ofReal_exp]; congr 1; push_cast
    linear_combination (Real.pi : ℂ) * I_sq
  have q4 : Periodic.qParam 1 (2*I) = (t:ℂ)^4 := by
    rw [← q]; simp only [Periodic.qParam, ← exp_nat_mul]; ring_nf
  have h1 : 0 < (I/2).im := by simp
  have h2 : 0 < (2*I).im := by simp
  have rel : (∏' n, (1 - eta_q n (I/2)))^8 = 16 * t * (∏' n, (1 - eta_q n (2*I)))^8 := by
    have h := congrArg (· ^ 8) (eta_comp_eq_csqrt_I_inv h2)
    have s (z : ℂ) : sqrt z ^ 8 = z ^ 4 := by
      rw [show 8 = 2 * 4 from rfl, pow_mul, sqrt, cpow_ofNat_inv_pow]
    have e : -1 / (2*I) = I/2 := by field_simp; ring_nf; simp
    have c : Periodic.qParam 24 (2*I) ^ 8 = Periodic.qParam 24 (I/2) ^ 8 * t := by
      rw [← q]; simp only [Periodic.qParam, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    simp only [Function.comp, e, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ModularForm.eta, mul_pow, inv_pow, s, c, I_pow_four] at h
    apply mul_left_cancel₀ (pow_ne_zero 8 (Periodic.qParam_ne_zero (h := 24) (I/2)))
    linear_combination h
  have T (z : ℂ) (hz : 0 < z.im) :=
    (multipliableLocallyUniformlyOn_eta.multipliable hz).hasProd.tendsto_prod_nat
  have P := pow_ne_zero 8 (eta_tprod_ne_zero h1)
  have L : ((1 / (16 * t) : ℝ) : ℂ) = (∏' n, (1 - eta_q n (2*I)))^8 / (∏' n, (1 - eta_q n (I/2)))^8 := by
    rw [rel] at P ⊢
    have := right_ne_zero_of_mul P
    rw [div_mul_cancel_right₀ this]; simp
  rw [← tendsto_ofReal_iff, L]
  refine (((T _ h2).pow 8).div ((T _ h1).pow 8) P).congr fun N => ?_
  simp [g, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  have : 1 - (t:ℂ)^(n+1) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ t0.le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos))
      n.succ_ne_zero)).ne'
  simp [eta_q, q, q4, add_comm 1]
  field_simp
  ring

lemma series (t : ℝ) (t0 : 0 < t) (L : ℝ) (hL : Tendsto (fun N => aeval t (g N)) atTop (𝓝 L)) :
    HasSum (fun j : ℕ => ((g j).coeff j : ℝ) * t ^ j) L := by
  have e (p : ℕ[X]) : HasSum (fun j => (p.coeff j : ℝ) * t ^ j) (aeval t p) := by
    rw [aeval_def, eval₂_eq_sum, sum_def]
    exact hasSum_sum_of_ne_finset_zero fun j hj => by simp [notMem_support_iff.mp hj]
  have h1 (M : ℕ) : ∑ j ∈ Finset.range M, ((g j).coeff j : ℝ) * t ^ j ≤ L := by
    have hm : Monotone fun N => aeval t (g N) := fun M N h =>
      hasSum_le (fun j => by gcongr; exact mono j h) (e _) (e _)
    refine le_trans ?_ (hm.ge_of_tendsto hL M)
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (sum_le_hasSum _ (fun _ _ => by positivity) (e (g M)))
    rw [coeff_stable M j (Finset.mem_range.mp hj).le]
  have hs := (summable_of_sum_range_le (fun _ => by positivity) h1).hasSum
  convert hs
  refine le_antisymm (le_of_tendsto' hL fun N => hasSum_le (fun j => ?_) (e _) hs)
    (Real.tsum_le_of_sum_range_le (fun _ => by positivity) h1)
  gcongr
  exact (mono j (le_max_left N j)).trans (coeff_stable _ j (le_max_right _ _)).le

lemma a_succ (n : ℕ) : a (n+1) = 32 * ((g n).coeff n : ℤ) := by
  have h : polyTrunc (n+1) = 1 + 32 * (X * (g (n+1)).map (Nat.castRingHom ℤ)) := by
    simp [polyTrunc, g, Polynomial.map_prod, mul_assoc]
  rw [a, h, ← coeff_stable (n+1) n n.le_succ]
  simp [coeff_one]

end OMA.A097243

open OMA.A097243 OMA.S_oeis_a097243 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097243.main := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h := ((series _ (Real.exp_pos _) _ lim).mul_left (32 * Real.exp (-Real.pi))).congr_fun
    (g := fun n => (a (n+1) : ℝ) / Real.exp (((n+1 : ℕ) : ℝ) * Real.pi)) fun n => by
      rw [a_succ, div_eq_mul_inv, ← Real.exp_neg, ← mul_neg, Real.exp_nat_mul]; push_cast; ring
  rw [show 32 * Real.exp (-Real.pi) * (1 / (16 * Real.exp (-Real.pi))) = 3 - 1 by field_simp; ring] at h
  simpa [show a 0 = 1 by simp [a, polyTrunc]] using h
