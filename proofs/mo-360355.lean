import OMAStatements.S_mo_360355

open OMA.S_mo_360355 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360355.main) := by
  intro h
  have sq0 {v : Coordinates 1} (hv : v ≠ 0) : (fun i => v i ^ 2) ≠ 0 :=
    fun h0 => hv <| funext fun i => by simpa using congrFun h0 i
  let f : ProjectiveSpace 1 → ProjectiveSpace 1 := Projectivization.lift
    (fun v => Projectivization.mk ℂ (fun i => v.1 i ^ 2) (sq0 v.2))
    fun a b t ht => (Projectivization.mk_eq_mk_iff' ..).2 ⟨t ^ 2, funext fun i => by
      change t ^ 2 * b.1 i ^ 2 = a.1 i ^ 2
      rw [show a.1 i = t * b.1 i from congrFun ht i, mul_pow]⟩
  have hf : IsEndomorphismOfDegree f 2 := ⟨fun i => MvPolynomial.X i ^ 2,
    fun i => MvPolynomial.isHomogeneous_X_pow i 2, fun v hv => by
      have he : (fun i => MvPolynomial.eval v (MvPolynomial.X i ^ 2)) = fun i => v i ^ 2 := by simp
      exact ⟨he.symm ▸ sq0 hv, by simp [f, he]⟩⟩
  let w : Coordinates 1 := ![1, 0]
  have hw : w ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
  let p := Projectivization.mk ℂ w hw
  have fp : f p = p := by
    simp only [p, f, Projectivization.lift_mk]
    exact (Projectivization.mk_eq_mk_iff' ..).2 ⟨1, funext fun i => by fin_cases i <;> simp [w]⟩
  have alg_p : IsProjectiveAlgebraic ({p} : Set (ProjectiveSpace 1)) :=
    ⟨{MvPolynomial.X 1}, by rintro _ rfl; exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 1⟩, fun v hv => by
      simp only [mem_singleton_iff, forall_eq, MvPolynomial.eval_X, p, Projectivization.mk_eq_mk_iff']
      refine ⟨fun ⟨t, ht⟩ => by simpa [w] using (congrFun ht 1).symm,
        fun h1 => ⟨v 0, funext fun i => by fin_cases i <;> simp [w, h1]⟩⟩⟩
  have hX : IsIrreducibleAlgebraic ({p} : Set (ProjectiveSpace 1)) :=
    ⟨alg_p, singleton_nonempty _, fun _ _ _ _ hsub => by simpa using hsub⟩
  have hi : f '' {p} = {p} := by simp [fp]
  haveI : Subsingleton ({p} : Set (ProjectiveSpace 1)) := Set.subsingleton_singleton.coe_sort
  have hd := h (n := 1) (d := 2) (by decide) (by decide) f hf {p} hX hi ∅
    ⟨⟨empty_subset _, ⟨{1}, by rintro _ rfl; exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩, by simp⟩,
      IsCoveringMap.of_discreteTopology _⟩, fun _ _ => empty_subset _⟩
  haveI : IsEmpty {Y : Set (ProjectiveSpace 1) // Y ⊆ ∅ ∧ IsIrreducibleAlgebraic Y} :=
    ⟨fun Y => let ⟨y, hy⟩ := Y.2.2.2.1; Y.2.1 hy⟩
  rw [algebraicDimension, Order.krullDim_eq_bot, WithBot.bot_add] at hd
  exact (Order.krullDim_ne_bot_iff.2 ⟨⟨{p}, Subset.rfl, hX⟩⟩) hd.symm
