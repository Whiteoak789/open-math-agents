import OMAReductions.R_oeis_a259776_c2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a259776_c2

private def mate (i : ℕ) := if i % 2 = 0 then i + 1 else i - 1

private theorem forced {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, 1 ≤ ((p i : ℤ) - (i : ℤ)).natAbs ∧
      ((p i : ℤ) - (i : ℤ)).natAbs ≤ 1) (i : Fin n) :
    (p i).val = mate i.val := by
  suffices ∀ k : ℕ, ∀ j : Fin n, j.val = k → (p j).val = mate j.val from this _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j hj
    have hj' := h j
    unfold mate
    split
    · rename_i he
      by_contra bad
      have hk : 2 ≤ k := by omega
      let a : Fin n := ⟨k-2, by omega⟩
      have ha := ih (k-2) (by omega) a rfl
      have hav : a.val = k-2 := rfl
      unfold mate at ha
      have eq : p a = p j := Fin.ext (by split at ha <;> omega)
      have := congrArg Fin.val (p.injective eq)
      omega
    · rename_i ho
      let a : Fin n := ⟨k-1, by omega⟩
      have hav : a.val = k-1 := rfl
      obtain ⟨b,hb⟩ := p.surjective a
      have hn := h b
      rw [hb] at hn
      by_cases e : b.val = j.val
      · rw [Fin.ext e] at hb
        rw [hb]
        omega
      have hl : b.val < k := by omega
      have hh := ih _ hl b rfl
      rw [hb] at hh
      unfold mate at hh
      split at hh <;> omega

private theorem value (n : ℕ) : A n 1 = if n % 2 = 0 then 1 else 0 := by
  unfold A
  split
  · rename_i he
    let f : Fin n → Fin n := fun i => ⟨mate i.val, by unfold mate; split <;> omega⟩
    have inv : Function.Involutive f := by
      intro i
      apply Fin.ext
      change mate (mate i.val) = i.val
      unfold mate
      split_ifs <;> omega
    let q : Equiv.Perm (Fin n) := ⟨f, f, inv, inv⟩
    apply Finset.card_eq_one.mpr
    refine ⟨q, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      exact Equiv.ext fun i => Fin.ext (forced p hp i)
    · rintro rfl i
      change 1 ≤ ((mate i.val : ℤ) - (i.val : ℤ)).natAbs ∧
        ((mate i.val : ℤ) - (i.val : ℤ)).natAbs ≤ 1
      unfold mate
      split <;> omega
  · rename_i ho
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    let i : Fin n := ⟨n-1, by omega⟩
    have hi : i.val = n-1 := rfl
    have hh := forced p (Finset.mem_filter.mp hp).2 i
    unfold mate at hh
    split at hh <;> omega

theorem OMA.solution : OMA.R_oeis_a259776_c2_R1_H2_R1.H1 := by
  change HasRecurrence 1 2 0 ∧ ∀ r N : ℕ, HasRecurrence 1 r N → 2 ≤ r
  constructor
  · refine ⟨![1, 0], fun n _ => ?_⟩
    simp [Fin.sum_univ_two, value, Nat.add_mod]
  · rintro r N ⟨c,h⟩
    by_contra! hr
    interval_cases r
    · have hh := h (2*N) (by omega)
      simp [value] at hh
    · have hh := h (2*N+1) (by omega)
      simp [value, Nat.add_mod] at hh
