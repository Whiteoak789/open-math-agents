import OMAStatements.S_oeis_a001277

open OMA.S_oeis_a001277

private lemma Q (c : ℕ) : ∀ d : ℕ, avoid (c + d + 2) (c + 1) =
    ((d : ℤ) + 1) * avoid (c + d + 1) (c + 1) + ((c : ℤ) + 1) * avoid (c + d + 1) c := by
  induction c with
  | zero =>
    intro d
    simp only [Nat.zero_add, Nat.cast_zero, zero_add, one_mul, avoid, Nat.add_sub_cancel]
    push_cast [Nat.factorial_succ]; ring
  | succ c ih =>
    intro d
    have h1 := ih (d + 1); have h2 := ih d
    have u3 : avoid (c + d + 3) (c + 2) = avoid (c + d + 3) (c + 1) - avoid (c + d + 2) (c + 1) := by rw [avoid]; rfl
    have u2 : avoid (c + d + 2) (c + 2) = avoid (c + d + 2) (c + 1) - avoid (c + d + 1) (c + 1) := by rw [avoid]; rfl
    have hs : avoid (c + d + 2) (c + 1) = avoid (c + d + 2) c - avoid (c + d + 1) c := by rw [avoid]; rfl
    have e1 : c + 1 + d + 2 = c + d + 3 := by omega
    have e2 : c + 1 + d + 1 = c + d + 2 := by omega
    have e3 : c + (d + 1) + 2 = c + d + 3 := by omega
    have e4 : c + (d + 1) + 1 = c + d + 2 := by omega
    rw [e3, e4] at h1; rw [e1, e2, u3, u2]; push_cast at h1 ⊢
    linear_combination h1 - h2 - ((c : ℤ) + 1) * hs

private lemma hDD (c : ℕ) : avoid (c + 2) (c + 2) = ((c : ℤ) + 1) * (avoid (c + 1) (c + 1) + avoid c c) := by
  have f1 : avoid (c + 2) (c + 2) = avoid (c + 2) (c + 1) - avoid (c + 1) (c + 1) := by rw [avoid]; rfl
  have f2 := Q c 0
  have f3 : avoid (c + 1) (c + 1) = avoid (c + 1) c - avoid c c := by rw [avoid]; rfl
  simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul] at f2
  linear_combination f1 + f2 - ((c : ℤ) + 1) * f3

private lemma a_eq (n : ℕ) : a n = ∑ j ∈ Finset.Ico 1 n, (j : ℤ) * avoid j (j - 1) := by
  unfold a
  rw [Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
  simpa [show n + 1 - n = 1 by omega] using
    Finset.sum_Ico_reflect (fun j => ((j : ℕ) : ℤ) * avoid j (j - 1)) 1 (by omega : n ≤ n + 1)

private lemma a_succ (c : ℕ) : a (c + 2) = a (c + 1) + avoid (c + 2) (c + 2) := by
  rw [a_eq, a_eq, Finset.sum_Ico_succ_top (by omega : 1 ≤ c + 1)]
  congr 1
  have f1 : avoid (c + 2) (c + 2) = avoid (c + 2) (c + 1) - avoid (c + 1) (c + 1) := by rw [avoid]; rfl
  have f2 := Q c 0; simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul] at f2
  rw [Nat.add_sub_cancel]; push_cast; linear_combination -f1 - f2

theorem OMA.solution : type_of% @OMA.S_oeis_a001277.main := by
  have hK : ∀ r : ℕ, avoid (r + 1) (r + 1) - ((r : ℤ) + 1) * avoid r r = (-1) ^ (r + 1) := fun r => by
    induction r with
    | zero => simp [avoid]
    | succ r ih => push_cast; linear_combination hDD r - ih
  constructor
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [if_pos (by decide)]; decide
    | succ n hn ih =>
      obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
      have hf : fixedBlock (c + 2) = fixedBlock (c + 1) + ((c : ℤ) + 2) * avoid (c + 1) (c + 1) := by
        unfold fixedBlock; rw [Finset.sum_range_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hk := hK (c + 1); push_cast at hk
      rcases Nat.even_or_odd (c + 1) with he | ho
      · rw [if_pos he] at ih; rw [if_neg (Nat.not_even_iff_odd.2 he.add_one)]
        linear_combination a_succ c + ih - hf + hk + Odd.neg_one_pow (α := ℤ) he.add_one
      · rw [if_neg (Nat.not_even_iff_odd.2 ho)] at ih; rw [if_pos ho.add_one]
        linear_combination a_succ c + ih - hf + hk + Even.neg_one_pow (α := ℤ) ho.add_one
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have s5 := a_succ (m + 3); have s4 := a_succ (m + 2); have s3 := a_succ (m + 1); have hd := hDD (m + 3)
    push_cast at hd ⊢
    linear_combination s5 - ((m : ℤ) + 4) * s4 - ((m : ℤ) + 4) * s3 + hd
