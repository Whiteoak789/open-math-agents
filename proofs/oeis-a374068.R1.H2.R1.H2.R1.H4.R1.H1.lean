import OMAReductions.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1

-- Credit: @JJYYY-JJY
-- OEIS A374068: https://oeis.org/A374068
-- Expand each prime as the sum of its positive increments. A labeling x
-- reorders all factors of a permanent monomial, so all (n+1)! choices agree.

open Finset OMA.S_oeis_a374068
open scoped Classical

private lemma telescope (P : ℕ → ℕ) (h : StrictMono P) (a : ℕ) :
    (∑ k ∈ range (a + 1), if k = 0 then P 0 else P k - P (k - 1)) = P a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    exact Nat.add_sub_of_le (h.monotone (Nat.le_succ _))

private lemma permSum (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (toeplitz n σ).permanent =
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∏ i, toeplitz n σ (π i) i := by
  rw [Matrix.permanent]
  symm
  refine sum_subset (subset_univ _) fun π _ hp => ?_
  have fixed : ∃ i, π i = i := by
    by_contra! h
    exact hp (Set.mem_toFinset.mpr h)
  obtain ⟨i, hi⟩ := fixed
  exact prod_eq_zero (mem_univ i) (by simp [hi, toeplitz])

theorem OMA.solution : OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n σ
  let P := Nat.nth Nat.Prime
  let D := fun k : ℕ => if k = 0 then P 0 else P k - P (k - 1)
  let R := fun i j : Fin (n+1) =>
    let d := i.val - j.val + (j.val - i.val) - 1
    if i = j then 0 else if h : d < n then (σ ⟨d, h⟩).val + 1 else 0
  let C := fun (i j : Fin (n+1)) (k : Fin n) => if k.val < R i j then 1 else 0
  have hp : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have partialSum (a : Fin n) :
      (∑ k : Fin n, if k.val < a.val + 1 then D k.val else 0) = P a.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < a.val + 1 then D k else 0), ← sum_filter]
    have h : (range n).filter (fun k => k < a.val + 1) = range (a.val + 1) := by
      ext k; simp; omega
    rw [h]
    exact telescope P hp _
  have cell (i j : Fin (n+1)) :
      (∑ k : Fin n, C i j k * D k.val) = toeplitz n σ j i := by
    have h : ((j.val : ℤ) - i.val).natAbs = i.val - j.val + (j.val - i.val) := by omega
    by_cases e : i = j
    · subst j; simp [C, R, toeplitz]
    simp only [C, R, if_neg e, toeplitz, if_neg (Ne.symm e), h, ite_mul, one_mul, zero_mul]
    split_ifs
    · exact partialSum _
    · simp
  constructor
  · intro f
    apply prod_pos
    intro i _
    split_ifs with h
    · exact (Nat.prime_nth_prime 0).pos
    · exact Nat.sub_pos_of_lt (hp (by omega))
  · change (∑ f : Fin (n+1) → Fin n,
        (∑ π ∈ (derangements (Fin (n+1))).toFinset,
          ∑ x : Equiv.Perm (Fin (n+1)), ∏ i, C (x i) (π (x i)) (f i)) *
          ∏ i, D (f i).val) = _
    simp only [sum_mul]
    rw [sum_comm, permSum, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [sum_comm]
    have label (x : Equiv.Perm (Fin (n+1))) :
        (∑ f : Fin (n+1) → Fin n,
          (∏ i, C (x i) (π (x i)) (f i)) * ∏ i, D (f i).val) =
        ∏ i, toeplitz n σ (π i) i := by
      simp only [← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (i : Fin (n+1)) (k : Fin n) => C (x i) (π (x i)) k * D k.val)]
      simp only [cell]
      exact Equiv.prod_comp x (fun i => toeplitz n σ (π i) i)
    simp only [label, sum_const, card_univ, smul_eq_mul]
