import OMAStatements.S_mse_4265952

open OMA.S_mse_4265952 Real

private noncomputable def v (x y : ℝ) : Point2 := WithLp.toLp 2 ![x, y]
private noncomputable def P : Fin 5 → Point2 :=
  ![v 144 0, v (-24) 99, v (-48) 56, v (-48) (-56), v (-24) (-99)]

private lemma pdist (x y z w : ℝ) : dist (v x y) (v z w) = √((x - z) ^ 2 + (y - w) ^ 2) := by
  simp [v, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq]
private lemma pnorm (x y : ℝ) : ‖v x y‖ = √(x ^ 2 + y ^ 2) := by
  simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
private lemma pproj (x y : ℝ) : projOnto (v 144 0) (v x y) = v x 0 := by
  simp only [projOnto, pnorm]; ext i
  fin_cases i <;> norm_num [v, PiLp.inner_apply, Fin.sum_univ_succ, real_inner_comm]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4265952.main) := by
  intro h
  have hnext (i : Fin 5) : P (i + 1) =
      ![v (-24) 99, v (-48) 56, v (-48) (-56), v (-24) (-99), v 144 0] i := by fin_cases i <;> rfl
  have hbad := h P 0
    (Or.inl fun i j hi hj => by
      rw [hnext]; fin_cases i <;> fin_cases j <;> first | exact (hi (by decide)).elim | exact (hj (by decide)).elim | norm_num [P, cross2, v])
    (by ext i; fin_cases i <;> norm_num [Fin.sum_univ_succ, P, v])
    (fun i j => by
      have hp : (200 : ℝ) < perimeter P / 3 := by
        have per : perimeter P = 502 + 2 * √2425 := by
          unfold perimeter; simp only [hnext]; norm_num [Fin.sum_univ_succ, P, pdist]; ring
        linarith [lt_sqrt_of_sq_lt (by norm_num : (49 : ℝ) ^ 2 < 2425)]
      refine lt_of_le_of_lt ?_ hp
      fin_cases i <;> fin_cases j <;> norm_num [P, pdist, sqrt_le_iff])
    (fun i => by fin_cases i <;> norm_num [P, pnorm, sqrt_le_iff])
  have hs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsq := sin_sq_add_cos_sq (π / 5); rw [cos_pi_div_five] at hsq
  have hf : 11 / 20 < sin (π / 5) := (abs_lt_of_sq_lt_sq'
    (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num : (5 : ℝ) < (5 / 2) ^ 2)] :
      (11 / 20 : ℝ) ^ 2 < sin (π / 5) ^ 2) hs.le).2
  rw [show ∑ i, dist (P 0) (projOnto (P 0) (P i)) = 720 by norm_num [Fin.sum_univ_succ, P, pproj, pdist],
      show ∑ i, dist (P 0) (P i) = 790 by norm_num [Fin.sum_univ_succ, P, pdist],
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hbad
  linarith
