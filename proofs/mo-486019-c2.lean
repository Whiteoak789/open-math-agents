import OMAStatements.S_mo_486019_c2

open OMA.S_mo_486019_c2 MvPolynomial

namespace OMA.P_mo_486019_c2

abbrev P := MvPolynomial (Fin 2) ℝ

def pt (x y : ℝ) : Fin 2 → ℝ := ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

def curve (x : ℝ) : ℝ := (x ^ 2 - 1) * (x ^ 2 - 9)

lemma axis_difference (h : P) (hd : h.totalDegree < 6) :
    eval (pt (-3) 0) h - 6 * eval (pt (-2) 0) h + 15 * eval (pt (-1) 0) h
      - 20 * eval (pt 0 0) h + 15 * eval (pt 1 0) h - 6 * eval (pt 2 0) h
      + eval (pt 3 0) h = 0 := by
  classical
  simp only [eval_eq', Fin.prod_univ_two, pt_zero, pt_one, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro d hm
  have hs := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by intros; rfl), Fin.sum_univ_two] at hs
  have hn : d 0 ≤ 5 := by omega
  interval_cases d 0 <;> ring

end OMA.P_mo_486019_c2

open OMA.P_mo_486019_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486019_c2.main) := by
  intro claim
  let x : P := X 0
  let y : P := X 1
  let r : P := y ^ 2 + (C (-8) * x ^ 4 + C 16 * x ^ 2)
  let f : P := x ^ 6 + r
  let g : P := y * (y - (x ^ 2 - C 1) * (x ^ 2 - C 9))
  have dr : r.totalDegree ≤ 4 := by
    dsimp [r]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [y, totalDegree_X_pow]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals exact (totalDegree_mul _ _).trans (by simp [x, totalDegree_X_pow])
  have df : f.totalDegree = 6 := by
    have hx : (x ^ 6).totalDegree = 6 := by simp [x, totalDegree_X_pow]
    exact (totalDegree_add_eq_left_of_totalDegree_lt (by omega :
      r.totalDegree < (x ^ 6).totalDegree)).trans hx
  have dg : g.totalDegree ≤ 5 := by
    have da (a : ℝ) : (x ^ 2 - C a).totalDegree ≤ 2 :=
      (totalDegree_sub_C_le _ _).trans (by simp [x, totalDegree_X_pow])
    have db := (totalDegree_mul (x ^ 2 - C 1) (x ^ 2 - C 9)).trans
      (Nat.add_le_add (da 1) (da 9))
    have dy : y.totalDegree = 1 := totalDegree_X 1
    refine (totalDegree_mul _ _).trans ?_
    rw [dy]
    change 1 + (y - (x ^ 2 - C 1) * (x ^ 2 - C 9)).totalDegree ≤ 1 + 4
    apply Nat.add_le_add_left
    exact (totalDegree_sub _ _).trans (max_le (by omega) db)
  have ef (v : Fin 2 → ℝ) : eval v f = (v 0 * ((v 0) ^ 2 - 4)) ^ 2 + (v 1) ^ 2 := by
    simp [f, r, x, y] <;> ring
  have eg (v : Fin 2 → ℝ) : eval v g = v 1 * (v 1 - curve (v 0)) := by
    simp [g, x, y, curve]
  have dgpos : 0 < g.totalDegree := by
    by_contra! hn
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
    have he : eval (pt 0 0) g = eval (pt 0 1) g := by rw [hc]; simp
    norm_num [eg, curve] at he
  obtain ⟨h, hh, hz⟩ := claim f g dgpos (by omega) (by
    intro v hv
    change eval v f = 0 at hv
    change eval v g = 0
    rw [ef] at hv
    have hy : v 1 = 0 := by nlinarith [sq_nonneg (v 0 * (v 0 ^ 2 - 4))]
    simp [eg, hy])
  let u (t : ℝ) := eval (pt t 0) h
  let w (t : ℝ) := eval (pt t (curve t)) h
  have uz (t : ℝ) (ht : t * (t ^ 2 - 4) = 0) : u t = 0 := by
    have hp : pt t 0 ∈ zeroSet f := by simp [zeroSet, ef, ht]
    rw [hz] at hp
    exact hp.2
  have wn (t : ℝ) : w t ≠ 0 := by
    intro ht
    have hp : pt t (curve t) ∈ zeroSet f := by
      rw [hz]
      exact ⟨by simp [zeroSet, eg], ht⟩
    change eval (pt t (curve t)) f = 0 at hp
    rw [ef, pt_zero, pt_one] at hp
    have ha : t * (t ^ 2 - 4) = 0 := by nlinarith [sq_nonneg (curve t)]
    have hb : curve t = 0 := by nlinarith [sq_nonneg (t * (t ^ 2 - 4))]
    rcases mul_eq_zero.mp ha with ht | ht
    · norm_num [curve, ht] at hb
    · have he : t ^ 2 = 4 := by linarith
      norm_num [curve, he] at hb
  have wc : Continuous w := by
    apply (continuous_eval h).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [curve] <;> fun_prop
  have agree (t : ℝ) (ht : curve t = 0) : w t = u t := by simp [w, u, ht]
  have hs := axis_difference h (by omega)
  change u (-3) - 6 * u (-2) + 15 * u (-1) - 20 * u 0 + 15 * u 1 - 6 * u 2 + u 3 = 0 at hs
  rw [uz (-2) (by norm_num), uz 0 (by norm_num), uz 2 (by norm_num),
    ← agree (-3) (by norm_num [curve]), ← agree (-1) (by norm_num [curve]),
    ← agree 1 (by norm_num [curve]), ← agree 3 (by norm_num [curve])] at hs
  rcases lt_or_gt_of_ne (wn 0) with hn | hp
  · have hall (t : ℝ) : w t < 0 := by
      by_contra! ht
      obtain ⟨s, he⟩ := intermediate_value_univ 0 t wc (show 0 ∈ Set.Icc (w 0) (w t)
        from ⟨hn.le, ht⟩)
      exact wn s he
    linarith [hall (-3), hall (-1), hall 1, hall 3]
  · have hall (t : ℝ) : 0 < w t := by
      by_contra! ht
      obtain ⟨s, he⟩ := intermediate_value_univ t 0 wc (show 0 ∈ Set.Icc (w t) (w 0)
        from ⟨ht, hp.le⟩)
      exact wn s he
    linarith [hall (-3), hall (-1), hall 1, hall 3]
