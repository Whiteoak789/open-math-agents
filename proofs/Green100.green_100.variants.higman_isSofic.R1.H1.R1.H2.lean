import OMAReductions.R_Green100_green_100_variants_higman_isSofic_R1_H1_R1

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R1.H2 := by
  intro n k hk f
  let toFun : Fin n → Fin n := fun x => if f^[k] x = x then f x else x
  let invFun : Fin n → Fin n := fun x => if f^[k] x = x then f^[k - 1] x else x
  have hpres : ∀ m (x : Fin n), f^[k] x = x → f^[k] (f^[m] x) = f^[m] x := by
    intro m x hx
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx]
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : f^[k] x = x
    · have hfx : f^[k] (f x) = f x := hpres 1 x hx
      simp only [toFun, invFun, if_pos hx, if_pos hfx]
      calc f^[k - 1] (f x) = f^[(k - 1) + 1] x := (Function.iterate_succ_apply f (k - 1) x).symm
        _ = f^[k] x := by rw [Nat.sub_add_cancel hk]
        _ = x := hx
    · simp only [toFun, invFun, if_neg hx]
  have hright : Function.RightInverse invFun toFun := by
    intro x
    by_cases hx : f^[k] x = x
    · have hfx : f^[k] (f^[k - 1] x) = f^[k - 1] x := hpres (k - 1) x hx
      simp only [toFun, invFun, if_pos hx, if_pos hfx]
      calc f (f^[k - 1] x) = f^[(k - 1) + 1] x := (Function.iterate_succ_apply' f (k - 1) x).symm
        _ = f^[k] x := by rw [Nat.sub_add_cancel hk]
        _ = x := hx
    · simp only [toFun, invFun, if_neg hx]
  let u : Equiv.Perm (Fin n) := ⟨toFun, invFun, hleft, hright⟩
  have hpow : ∀ m (x : Fin n), (u ^ m) x = if f^[k] x = x then f^[m] x else x := by
    intro m
    induction m with
    | zero =>
      intro x
      simp
    | succ m ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih x]
      by_cases hx : f^[k] x = x
      · have hfx : f^[k] (f^[m] x) = f^[m] x := hpres m x hx
        simp only [if_pos hx]
        change toFun (f^[m] x) = f^[m + 1] x
        simp only [toFun, if_pos hfx]
        exact (Function.iterate_succ_apply' f m x).symm
      · simp only [if_neg hx]
        change toFun x = x
        simp only [toFun, if_neg hx]
  refine ⟨u, ?_, ?_⟩
  · apply Equiv.Perm.ext
    intro x
    rw [hpow k x, Equiv.Perm.one_apply]
    split_ifs with hx
    · exact hx
    · rfl
  · unfold hammingDist
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hx ⊢
    intro hfix
    apply hx
    change toFun x = f x
    simp only [toFun, if_pos hfix]
