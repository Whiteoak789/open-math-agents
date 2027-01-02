import OMAStatements.S_mo_452188_c2
-- Problem: mo-452188-c2
-- Upstream: open-math-agents statements/mo-452188-c2.lean (declaration OMA.S_mo_452188_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Let u = m⁻¹ in R. Part 1: for n even, m·x = 0 ⟺ x = 0 ⟺ ∃ y, 0 = x; for n odd, 0 = 0 and y = u·x works. Part 2: swap the sums and reindex k ↦ k - i (Equiv.subRight). Part 3: e = δ₀ - u·1; reindexing gives conv e x = x - u·dim x, so conv e x = x ⟺ dim x = 0 (u a unit); dim e = 1 - m·u = 0, hence conv e e = e; e 1 = -u ≠ 0 since 1 ≠ 0 in Fin m for m ≥ 2.
-/
namespace OMA.S_mo_452188_c2

theorem sol_aux :
    ∀ (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ), 2 ≤ m → IsUnit (m : R) →
      (∀ (n : ℕ) (x : R),
        differential m (n + 1) x = 0 ↔ ∃ y : R, differential m n y = x) ∧
      (∀ x y : Fin m → R, dim (conv x y) = dim x * dim y) ∧
      (∃ e : Fin m → R, e ≠ 0 ∧ dim e = 0 ∧ conv e e = e ∧
        ∀ x : Fin m → R, dim x = 0 ↔ conv e x = x) := by
  intro R _ _ m hm hu
  have : NeZero m := ⟨by omega⟩
  obtain ⟨u, hu1⟩ : ∃ u : R, u * m = 1 := ⟨↑hu.unit⁻¹, hu.val_inv_mul⟩
  have hu2 : (m : R) * u = 1 := by rw [mul_comm, hu1]
  have hsum : ∀ (y : Fin m → R) (i : Fin m), ∑ k : Fin m, y (k - i) = ∑ k : Fin m, y k :=
    fun y i => Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
  have hconv : ∀ x y : Fin m → R, dim (conv x y) = dim x * dim y := by
    intro x y
    simp only [dim, conv]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hsum]
  refine ⟨?_, hconv, ?_⟩
  · intro n x
    rcases Nat.even_or_odd n with hn | hn
    · have h1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one
      simp only [differential, if_neg h1, if_pos hn]
      constructor
      · intro h
        refine ⟨0, ?_⟩
        have := congrArg (u * ·) h
        simp only [← mul_assoc, hu1, one_mul, mul_zero] at this
        exact this.symm
      · rintro ⟨_, rfl⟩
        simp
    · have h1 : Even (n + 1) := hn.add_one
      have h2 : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      simp only [differential, if_pos h1, if_neg h2, true_iff]
      exact ⟨u * x, by rw [← mul_assoc, hu2, one_mul]⟩
  · let e : Fin m → R := fun k => (if k = 0 then 1 else 0) - u
    have hce : ∀ x : Fin m → R, conv e x = fun k => x k - u * dim x := by
      intro x
      funext k
      simp only [conv, e, dim, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_zero, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (Equiv.subLeft k) (fun i => x (k - i)) x (fun _ => rfl)]
    have hde : dim e = 0 := by
      simp only [dim, e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu2, sub_self]
    have hdx : ∀ x : Fin m → R, dim x = 0 ↔ conv e x = x := by
      intro x
      rw [hce]
      constructor
      · intro h; funext k; rw [h, mul_zero, sub_zero]
      · intro h
        have := congrFun h 0
        have h3 : u * dim x = 0 := by
          have := sub_eq_self.mp this
          exact this
        have := congrArg ((m : R) * ·) h3
        simp only [← mul_assoc, hu2, one_mul, mul_zero] at this
        exact this
    refine ⟨e, ?_, hde, (hdx e).mp hde, hdx⟩
    intro he
    have h1 : (1 : Fin m) ≠ 0 := by
      rw [Ne, Fin.one_eq_zero_iff]; omega
    have := congrFun he 1
    simp only [e, if_neg h1, zero_sub, Pi.zero_apply, neg_eq_zero] at this
    have := congrArg ((m : R) * ·) this
    simp only [hu2, mul_zero] at this
    exact one_ne_zero this

end OMA.S_mo_452188_c2

theorem OMA.solution : type_of% @OMA.S_mo_452188_c2.main := OMA.S_mo_452188_c2.sol_aux
