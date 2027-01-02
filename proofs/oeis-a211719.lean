import OMAStatements.S_oeis_a211719

open OMA.S_oeis_a211719

private def sgn (i : ℕ) : ℤ := (-1) ^ i
private def B {n : ℕ} (M : Mat n) (i j : Fin (n + 1)) : ℤ := sgn i.1 * sgn j.1 * M i j

private lemma sgn_sq (i : ℕ) : sgn i * sgn i = 1 := by simp [sgn, ← pow_add, ← two_mul, pow_mul]

private lemma diag_fml {n : ℕ} (M : Mat n) (h : Valid M) (i j : Fin (n + 1)) :
    2 * B M i j = (M i i : ℤ) + M j j := by
  have row (i : Fin n) (j : Fin (n + 1)) : B M i.succ j - B M i.castSucc j = B M i.succ 0 - B M i.castSucc 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h0 := h.2 i j
      simp only [B, Fin.val_succ, Fin.val_castSucc, sgn, pow_succ] at ih ⊢
      linear_combination ih + (-1 : ℤ) ^ i.1 * (-1 : ℤ) ^ j.1 * h0
  have rect (i j : Fin (n + 1)) : B M i j + B M 0 0 = B M i 0 + B M 0 j := by
    induction i using Fin.induction with
    | zero => ring
    | succ i ih => linarith [row i j]
  have bsym (a b) : B M a b = B M b a := by unfold B; rw [h.1 a b]; ring
  have hii : B M i i = M i i := by simp [B, sgn_sq]
  have hjj : B M j j = M j j := by simp [B, sgn_sq]
  linarith [rect i j, rect i i, rect j j, bsym i 0, bsym j 0]

private abbrev Diag (n : ℕ) := {d : Fin (n + 1) → Entry // ∀ i, (d i : ℤ) % 2 = (d 0 : ℤ) % 2}
private noncomputable instance (n : ℕ) : Fintype (Diag n) := Fintype.ofFinite _

private def decode {n : ℕ} (d : Diag n) (i j : Fin (n + 1)) : Entry :=
  ⟨sgn i.1 * sgn j.1 * (((d.1 i : ℤ) + d.1 j) / 2), by
    have hi := Finset.mem_Icc.1 (d.1 i).2; have hj := Finset.mem_Icc.1 (d.1 j).2
    rw [Finset.mem_Icc]
    rcases neg_one_pow_eq_or ℤ i.1 with h | h <;> rcases neg_one_pow_eq_or ℤ j.1 with k | k <;>
      simp only [sgn, h, k] <;> omega⟩

private def equiv (n : ℕ) : Good n ≃ Diag n where
  toFun M := ⟨fun i => M.1 i i, fun i => by have := diag_fml M.1 M.2 i 0; dsimp; omega⟩
  invFun d := ⟨decode d, ⟨fun i j => by simp only [decode]; ring, fun i j => by
    have p1 := d.2 i.castSucc; have p2 := d.2 i.succ; have p3 := d.2 j.castSucc; have p4 := d.2 j.succ
    have hs : ((d.1 i.castSucc : ℤ) + d.1 j.castSucc) / 2 + ((d.1 i.succ : ℤ) + d.1 j.succ) / 2 =
        ((d.1 i.succ : ℤ) + d.1 j.castSucc) / 2 + ((d.1 i.castSucc : ℤ) + d.1 j.succ) / 2 := by omega
    simp only [decode, Fin.val_succ, Fin.val_castSucc, sgn, pow_succ]
    linear_combination (-1 : ℤ) ^ i.1 * (-1 : ℤ) ^ j.1 * hs⟩⟩
  left_inv M := Subtype.ext <| funext₂ fun i j => Subtype.ext <| by
    have hf := diag_fml M.1 M.2 i j
    change sgn i.1 * sgn j.1 * (((M.1 i i : ℤ) + M.1 j j) / 2) = M.1 i j
    rw [show ((M.1 i i : ℤ) + M.1 j j) / 2 = B M.1 i j by omega]
    unfold B
    rw [show sgn i.1 * sgn j.1 * (sgn i.1 * sgn j.1 * (M.1 i j : ℤ)) = (sgn i.1 * sgn i.1) * (sgn j.1 * sgn j.1) * M.1 i j by ring,
      sgn_sq, sgn_sq]; ring
  right_inv d := Subtype.ext <| funext fun i => Subtype.ext <| by
    change sgn i.1 * sgn i.1 * (((d.1 i : ℤ) + d.1 i) / 2) = d.1 i
    rw [sgn_sq]; omega

private def diagSplit (n : ℕ) : Diag n ≃ ((Fin (n + 1) → {x : Entry // (x : ℤ) % 2 = 0}) ⊕
    (Fin (n + 1) → {x : Entry // (x : ℤ) % 2 = 1})) where
  toFun d := if h : (d.1 0 : ℤ) % 2 = 0 then Sum.inl fun i => ⟨d.1 i, (d.2 i).trans h⟩
    else Sum.inr fun i => ⟨d.1 i, by have := d.2 i; omega⟩
  invFun | Sum.inl f => ⟨fun i => (f i).1, fun i => by rw [(f i).2, (f 0).2]⟩
         | Sum.inr f => ⟨fun i => (f i).1, fun i => by rw [(f i).2, (f 0).2]⟩
  left_inv d := by by_cases h : (d.1 0 : ℤ) % 2 = 0 <;> simp [h]
  right_inv | Sum.inl f => by simp [(f 0).2]
            | Sum.inr f => by simp [show ((f 0).1 : ℤ) % 2 ≠ 0 by have := (f 0).2; omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a211719.main := fun n _ => by
  rw [Fintype.card_congr (equiv n), Fintype.card_congr (diagSplit n), Fintype.card_sum,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card {x : Entry // (x : ℤ) % 2 = 0} = 11 by decide +kernel,
    show Fintype.card {x : Entry // (x : ℤ) % 2 = 1} = 12 by decide +kernel, Nat.add_comm]
  ring
