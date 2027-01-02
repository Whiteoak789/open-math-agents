import OMAStatements.S_oeis_a380179

/-!
Proof. `R(n,k)` counts the restricted growth strings of length `n` with `f i = i` for `i < k`.
Splitting on `f k = k` or `f k < k` (delete position `k`) gives
`R(n+1,k) = k R(n,k) + R(n+1,k+1)` and `R(n,n) = 1`. The closed form
`ψ(m,k) = Sum_{s<=m} (k+s)^m / s! * E(m+1-s)`, `E(r) = Sum_{l<r} (-1)^l / l!`,
satisfies the same recursion (an `(m+1)`-th forward difference of a degree-`m` polynomial
vanishes), so `R(m+k,k) = ψ(m,k)`. Summing over `k` and swapping sums gives the right side.
-/

namespace OMA.S_oeis_a380179

open Finset

def S {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ := (univ.filter (· < i)).sup (f · + 1)

def Rset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (rgs n).filter fun f => ∀ i : Fin n, (i : ℕ) < k → f i = i

lemma le_S {n : ℕ} {f : Fin n → ℕ} {i j : Fin n} (h : j < i) : f j + 1 ≤ S f i :=
  le_sup (f := (f · + 1)) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma S_le {n : ℕ} {f : Fin n → ℕ} {i : Fin n} {b : ℕ} (h : ∀ j < i, f j + 1 ≤ b) : S f i ≤ b :=
  Finset.sup_le fun j hj => h j (mem_filter.1 hj).2

lemma cond_le {n : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ S f i) (i : Fin n) : f i ≤ i := by
  induction i using WellFoundedLT.induction with
  | _ i ih => exact (h i).trans (S_le fun j hj => (ih j hj).trans_lt hj)

lemma mem_rgs {n : ℕ} {f : Fin n → ℕ} : f ∈ rgs n ↔ ∀ i, f i ≤ S f i :=
  mem_filter.trans <| and_iff_right_of_imp fun h =>
    Fintype.mem_piFinset.2 fun i => mem_range.2 <| (cond_le h i).trans_lt i.2

lemma pre_le {n : ℕ} {g : Fin n → ℕ} {i : Fin n} (h : ∀ j : Fin n, (j : ℕ) < i → g j = j) :
    (i : ℕ) ≤ S g i := by
  by_contra! hc
  have := le_S (f := g) (show (⟨S g i, by omega⟩ : Fin n) < i from hc)
  rw [h _ hc] at this
  exact Nat.not_succ_le_self _ this

lemma mem_removeNth {n : ℕ} {K : Fin (n + 1)} {f : Fin (n + 1) → ℕ} (h : f K < K) :
    f ∈ Rset (n + 1) K ↔ Fin.removeNth K f ∈ Rset n K := by
  have hp : (∀ i : Fin (n + 1), (i : ℕ) < K → f i = i) ↔
      ∀ j : Fin n, (j : ℕ) < K → Fin.removeNth K f j = j := by
    rw [Fin.forall_iff_succAbove K]
    refine (and_iff_right fun h => (lt_irrefl _ h).elim).trans (forall_congr' fun j => ?_)
    simp only [Fin.removeNth, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h
    · rfl
    · exact iff_of_true (fun h' => by rw [Fin.val_succ] at h'; omega) (fun h' => by omega)
  simp only [Rset, mem_filter, mem_rgs, hp]
  refine and_congr_left fun hg => ?_
  rw [Fin.forall_iff_succAbove K, and_iff_right (h.le.trans (pre_le (hp.2 hg)))]
  refine forall_congr' fun j => ?_
  suffices S f (K.succAbove j) = S (Fin.removeNth K f) j by rw [this]; rfl
  refine le_antisymm (S_le fun i hi => ?_)
    (S_le fun i hi => le_S (Fin.succAbove_lt_succAbove_iff.2 hi))
  rcases Fin.eq_self_or_eq_succAbove K i with rfl | ⟨i', rfl⟩
  · have hK : (i : ℕ) ≤ j := (Fin.lt_succAbove_iff_le_castSucc _ _).1 hi
    have := le_S (f := Fin.removeNth i f) (show (⟨f i, (h.trans_le hK).trans j.2⟩ : Fin n) < j from h.trans_le hK)
    rwa [hg _ h] at this
  · exact le_S (f := Fin.removeNth K f) (Fin.succAbove_lt_succAbove_iff.1 hi)

lemma Rset_rec (n : ℕ) (K : Fin (n + 1)) :
    (Rset (n + 1) K).card = K * (Rset n K).card + (Rset (n + 1) (K + 1)).card := by
  rw [← card_filter_add_card_filter_not (s := Rset (n + 1) K) (fun f => f K = K),
    Nat.add_comm (K * _)]
  congr 1
  · congr 1
    ext f
    simp only [Rset, mem_filter, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, or_imp, forall_and,
      forall_eq, and_assoc]
  · refine (card_equiv (s := range K ×ˢ Rset n K) (Fin.insertNthEquiv (fun _ => ℕ) K)
      fun ⟨v, g⟩ => ?_).symm.trans (by rw [card_product, card_range])
    simp only [mem_product, mem_range, mem_filter, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_apply_same]
    refine ⟨fun ⟨hv, hg⟩ => ⟨(mem_removeNth (by simpa)).2 (by simpa), hv.ne⟩, fun ⟨hf, hne⟩ => ?_⟩
    have hv : v < K := lt_of_le_of_ne (by simpa using cond_le (mem_rgs.1 (mem_filter.1 hf).1) K) hne
    exact ⟨hv, by simpa using (mem_removeNth (by simpa)).1 hf⟩

def E (r : ℕ) : ℚ := ∑ l ∈ range r, (-1) ^ l / l.factorial

def ψ (m k : ℕ) : ℚ := ∑ s ∈ range (m + 1), ((k : ℚ) + s) ^ m / s.factorial * E (m + 1 - s)

lemma zero_sum (m : ℕ) (y : ℚ) :
    ∑ s ∈ range (m + 2), (y + s) ^ m / s.factorial *
      ((-1) ^ (m + 1 - s) / (m + 1 - s).factorial) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) (j := m) (n := m + 1) (by omega)) y
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
  rw [← mul_right_inj' (show ((m + 1).factorial : ℚ) ≠ 0 by positivity), mul_zero, mul_sum, ← h]
  refine sum_congr rfl fun s hs => ?_
  rw [← Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hs), zsmul_eq_mul, nsmul_one]
  push_cast
  field_simp

lemma psi_rec (m k : ℕ) : ψ (m + 1) k = k * ψ m k + ψ m (k + 1) := by
  have key : ∑ s ∈ range (m + 2), ((k : ℚ) + s) ^ m / s.factorial * E (m + 2 - s) = ψ m k := by
    have h : ∀ s ∈ range (m + 2), E (m + 2 - s) =
        E (m + 1 - s) + (-1) ^ (m + 1 - s) / (m + 1 - s).factorial := fun s hs => by
      rw [Nat.succ_sub (mem_range_succ_iff.1 hs)]; exact sum_range_succ _ _
    rw [sum_congr rfl fun s hs => by rw [h s hs, mul_add], sum_add_distrib, zero_sum, add_zero,
      sum_range_succ, Nat.sub_self]
    simp [ψ, E]
  have h1 : ψ m (k + 1) =
      ∑ s ∈ range (m + 2), ((k : ℚ) + s) ^ m * s / s.factorial * E (m + 2 - s) := by
    rw [sum_range_succ']
    simp [ψ, Nat.factorial_succ]
    refine sum_congr rfl fun s _ => ?_
    field_simp
    ring
  rw [h1, ← key, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

lemma R_eq (m : ℕ) : ∀ k, ((Rset (m + k) k).card : ℚ) = ψ m k := by
  induction m with
  | zero =>
    have h (n : ℕ) : (Rset n n).card = 1 :=
      card_eq_one.2 ⟨Fin.val, eq_singleton_iff_unique_mem.2
        ⟨mem_filter.2 ⟨mem_rgs.2 fun _ => pre_le fun _ _ => rfl, fun _ _ => rfl⟩,
          fun _ hf => funext fun i => (mem_filter.1 hf).2 i i.2⟩⟩
    intro k
    rw [zero_add, h]
    simp [ψ, E]
  | succ m ih =>
    intro k
    rw [Nat.add_right_comm, psi_rec, ← ih, ← ih, ← Nat.add_assoc]
    exact_mod_cast Rset_rec (m + k) ⟨k, by omega⟩

theorem solution_main (n : ℕ) :
    (A347420 n : ℚ) = 2 ^ n + ∑ k ∈ Ico 1 n, T (n - 1) k := by
  have h : (A347420 n : ℚ) = ∑ k ∈ range (n + 1), ψ (n - k) k := by
    rw [A347420, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← R_eq, Nat.sub_add_cancel (mem_range_succ_iff.1 hk)]
    rfl
  rw [h]
  rcases n with _ | m
  · simp [ψ, E]
  have hR : 2 ^ (m + 1) + ∑ k ∈ Ico 1 (m + 1), T m k = ∑ i ∈ range (m + 1),
      E (m + 1 - i) * ∑ j ∈ range (i + 2), (i + 1 : ℚ) ^ (m - i + j) / j.factorial := by
    have hC := Nat.sum_range_choose (m + 1)
    rw [sum_range_succ, Nat.choose_self] at hC
    qify at hC
    have h1 : ∑ k ∈ range (m + 1), T m k = 1 + ∑ k ∈ Ico 1 (m + 1), T m k := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot m.succ_pos]
      simp [T, sum_range_succ]
    have h2 : ∑ k ∈ range (m + 1), T m k = -∑ k ∈ range (m + 1), ((m + 1).choose k : ℚ) +
        ∑ i ∈ range (m + 1), E (m + 1 - i) *
          ∑ j ∈ range (i + 2), (i + 1 : ℚ) ^ (m - i + j) / j.factorial := by
      simp only [T, sum_add_distrib, sum_neg_distrib]
      rw [sum_range_diag_flip (m + 1) fun i l => ∑ j ∈ range (i + 2),
        ((i + 1 : ℚ) ^ (m - i + j) * (-1) ^ l / (j.factorial * l.factorial))]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [E, sum_mul_sum]
      exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    linarith
  rw [show m + 1 - 1 = m from rfl, hR,
    sum_congr rfl fun k hk => show ψ (m + 1 - k) k = ∑ s ∈ range (m + 2 - k),
        ((k + s : ℕ) : ℚ) ^ (m + 1 - k) / s.factorial * E (m + 2 - (k + s)) by
      rw [ψ, show m + 1 - k + 1 = m + 2 - k by rw [mem_range] at hk; omega]
      exact sum_congr rfl fun s _ => by rw [Nat.cast_add, Nat.sub_add_eq],
    ← sum_range_diag_flip (m + 2) fun k s =>
      ((k + s : ℕ) : ℚ) ^ (m + 1 - k) / s.factorial * E (m + 2 - (k + s)),
    sum_range_succ']
  refine (add_eq_left.2 (by simp)).trans (sum_congr rfl fun i hi => ?_)
  rw [mem_range] at hi
  rw [mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [Nat.add_sub_cancel' (by omega), show m + 1 - (i + 2 - 1 - j) = m - i + j by omega,
    show i + 1 - (i + 2 - 1 - j) = j by omega, show m + 2 - (i + 1) = m + 1 - i by omega]
  push_cast
  ring

end OMA.S_oeis_a380179

theorem OMA.solution : type_of% @OMA.S_oeis_a380179.main := OMA.S_oeis_a380179.solution_main
