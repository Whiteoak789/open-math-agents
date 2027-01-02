import OMAStatements.S_mo_414031_c2

-- Problem: mo-414031-c2
-- Upstream: open-math-agents statements/mo-414031-c2.lean (declaration OMA.S_mo_414031_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We prove the forward parity implication for `d = N + 1` by index reversal `Fin.rev`, the
converse by extracting the `[X^{N - 2}]` coefficient `(N(N - 1) d / 2) * (N + 1 - d)` of
`A_N(X) - A_N(X - d)`, and the `N = 4, d = 5` formula by direct expansion.
-/

namespace OMA.P1

open OMA.S_mo_414031_c2

private lemma ambientHilbert_neg (N : ℕ) (x : ℚ) :
    ambientHilbert N (-x) = (-1 : ℚ) ^ N * ambientHilbert N (x - (N + 1 : ℚ)) := by
  unfold ambientHilbert
  rw [mul_div_assoc']
  congr 1
  have h1 : (∏ i : Fin N, (-x + (i.1 + 1 : ℚ))) =
      ∏ i : Fin N, (-1 : ℚ) * (x - (N + 1 : ℚ) + ((Fin.rev i).1 + 1 : ℚ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hrev : ((Fin.rev i).1 : ℚ) = (N : ℚ) - 1 - (i.1 : ℚ) := by
      have : (Fin.rev i).1 + i.1 + 1 = N := by
        simp [Fin.val_rev]; omega
      have hq : ((Fin.rev i).1 : ℚ) + (i.1 : ℚ) + 1 = (N : ℚ) := by exact_mod_cast this
      linarith
    rw [hrev]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Fintype.prod_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)
    _ _ (fun _ => rfl)

private noncomputable def ambPoly (N : ℕ) : Polynomial ℚ :=
  ∏ i : Fin N, (Polynomial.X + Polynomial.C ((i.1 + 1 : ℚ)))

private lemma ambPoly_eval (N : ℕ) (x : ℚ) :
    (ambPoly N).eval x = (N.factorial : ℚ) * ambientHilbert N x := by
  unfold ambPoly ambientHilbert
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [Polynomial.eval_prod, mul_div_cancel₀ _ hfac]
  simp

private lemma ambPoly_coeffs (N : ℕ) (hN1 : 1 ≤ N) :
    (ambPoly N).coeff N = 1 ∧
    (ambPoly N).coeff (N - 1) = (N : ℚ) * ((N : ℚ) + 1) / 2 ∧
    ∀ k, N < k → (ambPoly N).coeff k = 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      have h1 : ambPoly 1 = Polynomial.X + Polynomial.C (1 : ℚ) := by
        unfold ambPoly; simp
      refine ⟨by rw [h1, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num,
        by rw [h1, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num,
        fun k hk => ?_⟩
      rw [h1, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    | succ M =>
      have hstep : ambPoly (M + 2) = ambPoly (M + 1) * (Polynomial.X + Polynomial.C ((M + 2 : ℚ))) := by
        unfold ambPoly
        rw [Fin.prod_univ_castSucc]
        congr 1
        simp only [Fin.val_last]
        congr 1
        push_cast
        ring
      rcases ih (by omega) with ⟨hN, hN1', hgt⟩
      rw [Nat.add_sub_cancel] at hN1'
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          hN, hgt (M + 2) (by omega)]
        ring
      · rw [hstep, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, Nat.add_sub_cancel,
          Polynomial.coeff_mul_X, hN, hN1']
        push_cast
        ring
      · intro k hk
        rw [hstep, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hgt k (by omega)]
        cases k with
        | zero => omega
        | succ m =>
          rw [Polynomial.coeff_mul_X, hgt m (by omega)]
          ring

private lemma coeff_comp_X_sub_C_sub_two (N : ℕ) (hN : 2 ≤ N) (d : ℚ) :
    ((ambPoly N).comp (Polynomial.X - Polynomial.C d)).coeff (N - 2) =
      (ambPoly N).coeff (N - 2) -
        ((N - 1 : ℕ) : ℚ) * d * (ambPoly N).coeff (N - 1) +
        ((N.choose 2 : ℕ) : ℚ) * d ^ 2 * (ambPoly N).coeff N := by
  -- Use Taylor / binomial expansion of ambPoly N on ∑ k ∈ range (N + 1)
  have hdeg : (ambPoly N).natDegree ≤ N := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    exact (ambPoly_coeffs N (by omega)).2.2
  have hsum : ambPoly N = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C ((ambPoly N).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (ambPoly N) (N + 1) (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hsum]
  rw [Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((Polynomial.X - Polynomial.C d) ^ k).coeff (N - 2) =
        if k = N - 2 then 1
        else if k = N - 1 then -(((N - 1 : ℕ) : ℚ) * d)
        else if k = N then ((N.choose 2 : ℕ) : ℚ) * d ^ 2
        else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [sub_eq_add_neg, add_pow]
    simp only [Polynomial.finset_sum_coeff]
    have hcoeff_single : ∀ j ∈ Finset.range (k + 1),
        (Polynomial.X ^ j * (-Polynomial.C d) ^ (k - j) * (k.choose j : Polynomial ℚ)).coeff (N - 2) =
          if j = N - 2 then (-d) ^ (k - j) * (k.choose j : ℚ) else 0 := by
      intro j _
      have h1 : Polynomial.X ^ j * (-Polynomial.C d) ^ (k - j) * (k.choose j : Polynomial ℚ) =
          Polynomial.C ((-d) ^ (k - j) * (k.choose j : ℚ)) * Polynomial.X ^ j := by
        rw [← map_neg, ← map_pow, ← map_natCast Polynomial.C, map_mul]
        ring
      rw [h1, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : N - 2 = j
      · subst hj; simp
      · have hj' : j ≠ N - 2 := Ne.symm hj
        simp [hj, hj']
    rw [Finset.sum_congr rfl hcoeff_single]
    by_cases hlt : k < N - 2
    · have h1 : k ≠ N - 2 := by omega
      have h2 : k ≠ N - 1 := by omega
      have h3 : k ≠ N := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact if_neg (by omega)
    · have hmem : N - 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (N - 2) (fun j _ hj => if_neg hj) (fun h => (h hmem).elim),
        if_pos rfl]
      by_cases hk2 : k = N - 2
      · subst hk2; simp
      · rw [if_neg hk2]
        by_cases hk1 : k = N - 1
        · subst hk1
          rw [if_pos rfl]
          have hsub : N - 1 - (N - 2) = 1 := by omega
          have hch : (N - 1).choose (N - 2) = N - 1 := by
            rw [← Nat.choose_symm (by omega : N - 2 ≤ N - 1), hsub, Nat.choose_one_right]
          rw [hsub, pow_one, hch]
          ring
        · rw [if_neg hk1]
          have hkN : k = N := by omega
          rw [hkN, if_pos rfl]
          have hsub : N - (N - 2) = 2 := by omega
          have hch : N.choose (N - 2) = N.choose 2 := by
            rw [← Nat.choose_symm (by omega : N - 2 ≤ N), hsub]
          rw [hsub, hch]
          ring
  rw [Finset.sum_congr rfl (fun k hk => by rw [hterm k hk])]
  have hN2 : N - 2 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hN1 : N - 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hN0 : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hS : ∑ k ∈ Finset.range (N + 1),
      (ambPoly N).coeff k *
        (if k = N - 2 then (1 : ℚ)
         else if k = N - 1 then -(((N - 1 : ℕ) : ℚ) * d)
         else if k = N then ((N.choose 2 : ℕ) : ℚ) * d ^ 2
         else 0) =
      ∑ k ∈ ({N - 2, N - 1, N} : Finset ℕ),
        (ambPoly N).coeff k *
          (if k = N - 2 then (1 : ℚ)
           else if k = N - 1 then -(((N - 1 : ℕ) : ℚ) * d)
           else if k = N then ((N.choose 2 : ℕ) : ℚ) * d ^ 2
           else 0) := by
    refine (Finset.sum_subset (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl | rfl <;> assumption) ?_).symm
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [if_neg hk.1, if_neg hk.2.1, if_neg hk.2.2, mul_zero]
  rw [hS]
  have hne1 : N - 2 ≠ N - 1 := by omega
  have hne2 : N - 2 ≠ N := by omega
  have hne3 : N - 1 ≠ N := by omega
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton]
  rw [if_pos rfl, if_neg hne1.symm, if_pos rfl, if_neg hne2.symm, if_neg hne3.symm, if_pos rfl]
  ring

theorem sol_aux :
    (∀ (N : ℕ), 2 ≤ N → ∀ d : ℚ, 0 < d →
      ((N + 1 : ℚ) - d = 0 ↔
        ∀ x : ℚ, hypersurfaceHilbert N d (-x) =
          (-1 : ℚ) ^ (N - 1) * hypersurfaceHilbert N d x)) ∧
    (∀ d : ℚ, (5 : ℚ) - d = 0 →
      ∀ x : ℚ, hypersurfaceHilbert 4 d x = (5 * x ^ 3 + 25 * x) / 6) := by
  refine ⟨fun N hN d hd => ⟨?_, ?_⟩, ?_⟩
  · intro hd_eq x
    have hdN : d = (N + 1 : ℚ) := by linarith
    subst hdN
    unfold hypersurfaceHilbert
    have h1 := ambientHilbert_neg N x
    have h2 := ambientHilbert_neg N (x + (N + 1 : ℚ))
    have h2' : ambientHilbert N (-x - (N + 1 : ℚ)) = (-1 : ℚ) ^ N * ambientHilbert N x := by
      have : -x - (N + 1 : ℚ) = -(x + (N + 1 : ℚ)) := by ring
      rw [this, h2]
      have : x + (N + 1 : ℚ) - (N + 1 : ℚ) = x := by ring
      rw [this]
    rw [h1, h2']
    have hsign : (-1 : ℚ) ^ N = -((-1 : ℚ) ^ (N - 1)) := by
      have : N = (N - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hsign]
    ring
  · intro hpar
    let P : Polynomial ℚ := ambPoly N - (ambPoly N).comp (Polynomial.X - Polynomial.C d)
    have hP_eval : ∀ x : ℚ, P.eval x = (N.factorial : ℚ) * hypersurfaceHilbert N d x := by
      intro x
      simp only [P, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
        Polynomial.eval_C, ambPoly_eval, hypersurfaceHilbert, mul_sub]
    have hQ_zero : ∀ x : ℚ,
        (P.comp (-Polynomial.X) - Polynomial.C ((-1 : ℚ) ^ (N - 1)) * P).eval x = 0 := by
      intro x
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hP_eval]
      rw [hpar x]
      ring
    have hQ_eq : P.comp (-Polynomial.X) - Polynomial.C ((-1 : ℚ) ^ (N - 1)) * P = 0 :=
      Polynomial.funext fun x => by simpa using hQ_zero x
    have hcoeff0 : (P.comp (-Polynomial.X) - Polynomial.C ((-1 : ℚ) ^ (N - 1)) * P).coeff (N - 2) = 0 := by
      rw [hQ_eq, Polynomial.coeff_zero]
    have hP_coeff0 : P.coeff (N - 2) = 0 := by
      have hneg_coeff : ∀ (Q : Polynomial ℚ) (m : ℕ),
          (Q.comp (-Polynomial.X)).coeff m = (-1 : ℚ) ^ m * Q.coeff m := by
        intro Q m
        refine Polynomial.induction_on' Q (fun p q hp hq => ?_) (fun n a => ?_)
        · rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; ring
        · have hC : (-1 : Polynomial ℚ) ^ n = Polynomial.C ((-1 : ℚ) ^ n) := by simp
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow,
            ← mul_assoc, hC, ← map_mul,
            Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
          by_cases hmn : m = n
          · subst hmn; simp [mul_comm]
          · simp [hmn]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hneg_coeff P (N - 2)] at hcoeff0
      have hsign : (-1 : ℚ) ^ (N - 1) = -((-1 : ℚ) ^ (N - 2)) := by
        have : N - 1 = (N - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [hsign] at hcoeff0
      have h2 : (2 : ℚ) * (-1 : ℚ) ^ (N - 2) * P.coeff (N - 2) = 0 := by linarith
      have hne : (2 : ℚ) * (-1 : ℚ) ^ (N - 2) ≠ 0 := by
        exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
      exact (mul_eq_zero.mp h2).resolve_left hne
    have hP_val : P.coeff (N - 2) =
        ((N - 1 : ℕ) : ℚ) * d * ((N : ℚ) * ((N : ℚ) + 1) / 2) -
        ((N.choose 2 : ℕ) : ℚ) * d ^ 2 := by
      simp only [P, Polynomial.coeff_sub, coeff_comp_X_sub_C_sub_two N hN d,
        (ambPoly_coeffs N (by omega)).1, (ambPoly_coeffs N (by omega)).2.1]
      ring
    rw [hP_val] at hP_coeff0
    have hch2 : ((N.choose 2 : ℕ) : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
      have h2 : ((N * (N - 1) / 2 : ℕ) : ℚ) * 2 = ((N * (N - 1) : ℕ) : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel h1
      have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [Nat.cast_mul, hsub] at h2
      linarith
    have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hch2, hsub] at hP_coeff0
    have hfac : ((N : ℚ) * ((N : ℚ) - 1) * d / 2) * ((N + 1 : ℚ) - d) = 0 := by linarith
    have hpos : (N : ℚ) * ((N : ℚ) - 1) * d / 2 ≠ 0 := by
      have hN0 : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
      have hN1 : (0 : ℚ) < (N : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
        linarith
      positivity
    exact (mul_eq_zero.mp hfac).resolve_left hpos
  · intro d hd x
    have hd5 : d = 5 := by linarith
    subst hd5
    unfold hypersurfaceHilbert ambientHilbert
    simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [Nat.factorial]
    ring


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_414031_c2.main := OMA.P1.sol_aux
