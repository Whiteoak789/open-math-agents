import OMAStatements.S_mo_459313
open MeasureTheory OMA.S_mo_459313
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  have mN {n : ℕ} (σ ε : ℝ) : MeasurableSet (nearBoth (n := n) σ ε) := by
    have ce s : Continuous (endpoint (n := n) s) := by unfold endpoint direction; fun_prop
    exact ((isOpen_lt (ce σ).norm continuous_const).inter (isOpen_lt (ce (1 - σ)).norm continuous_const)).measurableSet
  have pack (n : ℕ) (σ ε : ℝ) (S : Finset Phase) (h : (↑S : Set Phase).Pairwise fun a b => 2 * ε ≤ ‖direction a - direction b‖) :
      (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
    let sh (a : Phase) : Fin (n + 1) → Phase := Fin.cons a 0
    let U (a : Phase) := (fun x => sh a + x) ⁻¹' nearBoth σ ε
    have hd : (↑S : Set Phase).PairwiseDisjoint U := fun a ha b hb hab => Set.disjoint_left.2 fun x hxa hxb => by
      have hz : ‖(AddCircle.toCircle (x 0) : ℂ)‖ = 1 := by simpa using mem_sphere_iff_norm.1 (AddCircle.toCircle (x 0)).2
      have h2 := norm_sub_le (endpoint σ (sh a + x)) (endpoint σ (sh b + x))
      rw [show ‖endpoint σ (sh a + x) - endpoint σ (sh b + x)‖ = ‖direction a - direction b‖ by
        simp [endpoint, Fin.sum_univ_succ, sh, direction, AddCircle.toCircle_add, ← sub_mul, hz]] at h2
      exact (not_lt_of_ge (h ha hb hab)) (h2.trans_lt (by simpa [two_mul] using add_lt_add hxa.1 hxb.1))
    have he a : phases (n + 1) (U a) = phases (n + 1) (nearBoth σ ε) :=
      (measurePreserving_pi _ _ fun i => measurePreserving_add_left AddCircle.haarAddCircle (sh a i)).measure_preimage (mN (n := n + 1) σ ε).nullMeasurableSet
    have hu := measure_biUnion_finset hd (fun _ _ => (mN σ ε).preimage (measurable_const.add measurable_id)) (μ := phases (n + 1))
    rw [Finset.sum_congr rfl fun i _ => he i, Finset.sum_const, nsmul_eq_mul] at hu
    rw [← hu]; unfold phases; exact prob_le_one
  refine ⟨pack, fun n σ ε hε => ?_⟩
  let a : Phase := ((1 / 2 : ℝ) : Phase)
  have ha : direction a = -1 := by change (Circle.exp _ : ℂ) = -1; rw [Circle.coe_exp]; convert Complex.exp_pi_mul_I using 2 <;> push_cast <;> ring
  have hz : direction 0 = 1 := by simp [direction]
  have hne : (0 : Phase) ≠ a := fun h => by rw [← h, hz] at ha; norm_num at ha
  have hp : (↑({0, a} : Finset Phase) : Set Phase).Pairwise fun x y => 2 * ε ≤ ‖direction x - direction y‖ := by
    intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · norm_num [hz, ha]; linarith
    · norm_num [hz, ha]; linarith
    · exact (hxy rfl).elim
  exact (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).2 (by simpa [hne, mul_comm] using pack n σ ε {0, a} hp)
