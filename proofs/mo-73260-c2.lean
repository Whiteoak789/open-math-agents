import OMAStatements.S_mo_73260_c2
-- Problem: mo-73260-c2
-- Upstream: open-math-agents statements/mo-73260-c2.lean (declaration OMA.S_mo_73260_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Invertibility of arbitrary n x n generalized Vandermonde matrices at distinct positive reals via Rolle's theorem induction on n and Tuple.sort. -/
namespace OMA.P1
open OMA.S_mo_73260_c2

private lemma gen_vandermonde_zero_coeffs :
    ∀ (n : ℕ) (m : Fin n → ℝ), StrictMono m →
      ∀ (x : Fin n → ℝ), (∀ i, 0 < x i) → StrictMono x →
      ∀ (c : Fin n → ℝ), (∀ j, ∑ i : Fin n, c i * (x j) ^ (m i) = 0) →
      ∀ i, c i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro m hm x hxpos hxmono c hzero
    cases n with
    | zero =>
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have h0 := hzero 0
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (Real.rpow_pos_of_pos (hxpos 0) _))
    | succ n =>
      let g : ℝ → ℝ := fun t => c 0 + ∑ i : Fin (n + 1), c i.succ * t ^ (m i.succ - m 0)
      have hg_zero : ∀ j : Fin (n + 2), g (x j) = 0 := by
        intro j
        have h1 : g (x j) = (x j) ^ (-m 0) * ∑ i : Fin (n + 2), c i * (x j) ^ (m i) := by
          dsimp only [g]
          conv_rhs => rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
          congr 1
          · rw [← mul_assoc, mul_comm ((x j) ^ (-m 0)), mul_assoc,
              ← Real.rpow_add (hxpos j), neg_add_cancel, Real.rpow_zero, mul_one]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, mul_comm ((x j) ^ (-m 0)), mul_assoc,
              ← Real.rpow_add (hxpos j), add_comm (-m 0) (m i.succ), ← sub_eq_add_neg]
        rw [h1, hzero j, mul_zero]
      have hg_deriv : ∀ t : ℝ, 0 < t →
          HasDerivAt g (∑ i : Fin (n + 1), (c i.succ * (m i.succ - m 0)) * t ^ (m i.succ - m 0 - 1)) t := by
        intro t ht
        have hsum : HasDerivAt (fun s => ∑ i : Fin (n + 1), c i.succ * s ^ (m i.succ - m 0))
            (∑ i : Fin (n + 1), c i.succ * ((m i.succ - m 0) * t ^ (m i.succ - m 0 - 1))) t := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul (c i.succ)
        have hadd := (hasDerivAt_const t (c 0)).add hsum
        rw [zero_add] at hadd
        refine hadd.congr_deriv ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      have hex_y : ∀ j : Fin (n + 1), ∃ y : ℝ, x j.castSucc < y ∧ y < x j.succ ∧ deriv g y = 0 := by
        intro j
        have hlt : x j.castSucc < x j.succ := hxmono (Fin.castSucc_lt_succ (i := j))
        have hcont : ContinuousOn g (Set.Icc (x j.castSucc) (x j.succ)) := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (hxpos j.castSucc) ht.1
          exact (hg_deriv t htpos).continuousAt.continuousWithinAt
        obtain ⟨y, ⟨hy1, hy2⟩, hy_deriv⟩ := exists_deriv_eq_zero hlt hcont (by rw [hg_zero, hg_zero])
        exact ⟨y, hy1, hy2, hy_deriv⟩
      choose y hy1 hy2 hy_deriv using hex_y
      have hy_pos : ∀ j : Fin (n + 1), 0 < y j := fun j => lt_trans (hxpos j.castSucc) (hy1 j)
      have hy_mono : StrictMono y := by
        intro j₁ j₂ hj
        have hle : x j₁.succ ≤ x j₂.castSucc := by
          refine hxmono.monotone ?_
          exact Fin.le_def.mpr (by simp [Fin.val_succ, Fin.val_castSucc]; exact hj)
        exact lt_trans (lt_of_lt_of_le (hy2 j₁) hle) (hy1 j₂)
      have hm'_mono : StrictMono (fun i : Fin (n + 1) => m i.succ - m 0 - 1) := by
        intro i₁ i₂ hi
        have := hm (Fin.succ_lt_succ_iff.mpr hi)
        linarith
      have hc'_zero : ∀ j : Fin (n + 1),
          ∑ i : Fin (n + 1), (c i.succ * (m i.succ - m 0)) * (y j) ^ (m i.succ - m 0 - 1) = 0 := by
        intro j
        rw [← (hg_deriv (y j) (hy_pos j)).deriv, hy_deriv j]
      have hsucc0 := ih (fun i => m i.succ - m 0 - 1) hm'_mono y hy_pos hy_mono
        (fun i => c i.succ * (m i.succ - m 0)) hc'_zero
      have hc_succ : ∀ i : Fin (n + 1), c i.succ = 0 := by
        intro i
        have hmi : m i.succ - m 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hm (Fin.succ_pos i)))
        exact (mul_eq_zero.mp (hsucc0 i)).resolve_right hmi
      have hc0 : c 0 = 0 := by
        have h0 := hg_zero 0
        simp only [g, hc_succ, zero_mul, Finset.sum_const_zero, add_zero] at h0
        exact h0
      intro i
      refine Fin.cases hc0 hc_succ i

private lemma gen_vandermonde_det_ne_zero (n : ℕ) (m : Fin n → ℝ) (hm : StrictMono m)
    (x : Fin n → ℝ) (hxpos : ∀ i, 0 < x i) (hxinj : Function.Injective x) :
    (Matrix.of fun i j : Fin n => (x j) ^ (m i)).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n => (x j) ^ (m i)
  intro hdet
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  -- Sort x via Tuple.sort
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  have hx_sorted : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hxinj.comp σ.injective)
  have hzero : ∀ j : Fin n, ∑ i : Fin n, c i * ((x ∘ σ) j) ^ (m i) = 0 := by
    intro j
    have hj := congrFun hMc (σ j)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Pi.zero_apply] at hj
    simpa [Function.comp_def, mul_comm] using hj
  have hc0 := gen_vandermonde_zero_coeffs n m hm (x ∘ σ) (fun j => hxpos (σ j)) hx_sorted c hzero
  exact hc_ne (funext hc0)

theorem sol_aux :
    (∀ (n : ℕ) (m : Fin n → ℝ), StrictMono m →
      ∀ (x : Fin n → ℝ), (∀ i, 0 < x i) → Function.Injective x →
        (Matrix.of fun i j : Fin n => (x j) ^ (m i)).det ≠ 0) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ), StrictMono m →
      ∀ (x : Fin n → ℝ), (∀ i, 0 < x i) → Function.Injective x →
        (Matrix.of fun i j : Fin n => (x j) ^ (m i)).det ≠ 0) := by
  refine ⟨gen_vandermonde_det_ne_zero, ?_⟩
  intro n m hm x hxpos hxinj
  have hmR : StrictMono (fun i : Fin n => (m i : ℝ)) := fun i j hij =>
    Nat.cast_lt.mpr (hm hij)
  have h := gen_vandermonde_det_ne_zero n (fun i => (m i : ℝ)) hmR x hxpos hxinj
  convert h using 2
  ext i j
  exact (Real.rpow_natCast (x j) (m i)).symm


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_73260_c2.main := OMA.P1.sol_aux
