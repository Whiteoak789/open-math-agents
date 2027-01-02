import OMAStatements.S_mo_224357_c2

open OMA.S_mo_224357_c2
open scoped BigOperators

namespace OMA.P_mo_224357_c2

variable {m : ℕ}

lemma bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := a.val_lt
  rcases show a.val = 0 ∨ a.val = 1 by omega with h | h
  · exact Or.inl ((ZMod.val_eq_zero a).mp h)
  · exact Or.inr ((ZMod.val_eq_one (by decide) a).mp h)

lemma bit_power (a b c : ZMod 2) :
    (-1 : ℝ) ^ ((a + b).val * c.val) =
      (-1 : ℝ) ^ (a.val * c.val) * (-1 : ℝ) ^ (b.val * c.val) := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    norm_num [show (1 : ZMod 2) + 1 = 0 by decide,
      show (1 : ZMod 2).val = 1 by decide, show (2 : ZMod 2).val = 0 by decide]

lemma chi_add_left (x y u : Fin m → ZMod 2) :
    chi (x + y) u = chi x u * chi y u := by
  simp only [chi, dot2, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => bit_power (x i) (y i) (u i)

lemma chi_swap (x y : Fin m → ZMod 2) : chi x y = chi y x := by
  simp only [chi, dot2, Nat.mul_comm]

lemma cancel_shift (x y : Fin m → ZMod 2) : x + (y + x) = y := by
  funext i
  change x i + (y i + x i) = y i
  rcases bit_cases (x i) with h | h <;> rw [h] <;>
    simp [add_left_comm, show (1 : ZMod 2) + 1 = 0 by decide]

lemma sum_chi (z : Fin m → ZMod 2) :
    (∑ u : Fin m → ZMod 2, chi z u) = if z = 0 then (2 : ℝ) ^ m else 0 := by
  classical
  split_ifs with hz
  · subst z
    simp [chi, dot2, Fintype.card_pi, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    have hzi := (bit_cases (z i)).resolve_left hi
    let e : Fin m → ZMod 2 := fun j => if j = i then 1 else 0
    have he : chi e z = -1 := by
      have hd : dot2 e z = 1 := by
        unfold dot2
        rw [Finset.sum_eq_single i]
        · simp [e, hzi, show (1 : ZMod 2).val = 1 by decide]
        · intro j _ hj
          simp [e, hj]
        · simp
      simp [chi, hd]
    have hs := Equiv.sum_comp (Equiv.addRight e) (fun u => chi z u)
    change (∑ u : Fin m → ZMod 2, chi z (u + e)) = _ at hs
    have hterm (u : Fin m → ZMod 2) : chi z (u + e) = -(chi z u) := by
      rw [chi_swap z, chi_add_left, he, chi_swap u z, mul_neg_one]
    simp only [hterm, Finset.sum_neg_distrib] at hs
    linarith

lemma transform_corr (f g : (Fin m → ZMod 2) → ℝ) (u : Fin m → ZMod 2) :
    wht (corr2 f g) u = wht f u * wht g u := by
  simp only [wht, corr2, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine (Equiv.sum_comp (Equiv.addRight x) (fun a => chi a u * (f x * g (x + a)))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro y _
  change chi (y + x) u * (f x * g (x + (y + x))) = _
  rw [cancel_shift, chi_add_left]
  ring

lemma transform_inv (f : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) :
    (∑ u : Fin m → ZMod 2, chi a u * wht f u) = (2 : ℝ) ^ m * f a := by
  classical
  simp only [wht, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : Fin m → ZMod 2, (∑ u : Fin m → ZMod 2, chi (a + x) u) * f x := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.sum_mul, chi_add_left, mul_assoc]
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · have ha := cancel_shift a 0
        simp [sum_chi, show a + a = 0 by simpa using ha]
      · intro x _ hx
        have hax : a + x ≠ 0 := by
          intro h
          have hc := cancel_shift x a
          rw [h, add_zero] at hc
          exact hx hc
        simp [sum_chi, hax]
      · simp

lemma corr_max (f : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) :
    corr2 f f a ≤ corr2 f f 0 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) =>
    show 2 * (f x * f (x + a)) ≤ f x * f x + f (x + a) * f (x + a) by
      nlinarith [sq_nonneg (f x - f (x + a))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [show (∑ x, f (x + a) * f (x + a)) = ∑ x, f x * f x from
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x * f x)] at h
  simp only [corr2, add_zero]
  linarith

end OMA.P_mo_224357_c2

open OMA.P_mo_224357_c2

theorem OMA.solution : type_of% @OMA.S_mo_224357_c2.main := by
  refine ⟨fun _ => transform_corr, ?_, fun _ => corr_max, ?_⟩
  · intro m f g a
    have h := transform_inv (corr2 f g) a
    simp only [transform_corr, ← mul_assoc] at h
    rw [h]
    field_simp
  · intro n a b ha hb σ
    exact (ha.monovary hb).sum_mul_comp_perm_le_sum_mul
