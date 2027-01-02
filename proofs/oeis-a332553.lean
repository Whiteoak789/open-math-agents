import OMAStatements.S_oeis_a332553

namespace OMA.A332553Proof

open OMA.S_oeis_a332553

lemma two_mul_T (i : ℕ) : 2 * T i = i * (i + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd

lemma sol (x : ℕ) (hx : 2 ≤ x) : 2 ≤ T x - 1 ∧ T x + T (T x - 1) = T (T x) := by
  have h : 3 ≤ T x := by nlinarith [two_mul_T x]
  obtain ⟨s, hs⟩ : ∃ s, T x = s + 1 := ⟨T x - 1, by omega⟩
  rw [hs, Nat.add_sub_cancel]
  exact ⟨by omega, by linarith [two_mul_T s, two_mul_T (s + 1)]⟩

lemma key (J n : ℕ) (hn : 2 ≤ n) (h : n + 1 < T J) :
    0 < (a n : ℚ) ∧ a n < A082183 n ∧ (n : ℚ) / a n ≤ (J + 1) / 2 := by
  have s := sol n hn
  have hk : 0 < A082183 n ∧ ∃ m, T n + T (A082183 n) = T m :=
    Nat.sInf_mem (⟨T n - 1, by omega, _, s.2⟩ : ∃ k, 0 < k ∧ ∃ m, T n + T k = T m)
  have hm : T n + T (A082183 n) = T (A082184 n) := Nat.sInf_mem hk.2
  have ht := two_mul_T J
  unfold a
  generalize A082183 n = k at hk hm ⊢
  generalize A082184 n = m at hm ⊢
  replace hm : n * (n + 1) + k * (k + 1) = m * (m + 1) := by
    linarith [two_mul_T n, two_mul_T k, two_mul_T m]
  have h1 : n < m := by nlinarith [hk.1]
  have h2 : m < n + k := by nlinarith
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1.le
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' (show c ≤ k by omega)
  have e : A * (A + 1) + 2 * A * c = 2 * n * c := by linarith
  have H : 2 * n ≤ (J + 1) * A := by
    rcases le_or_gt J A with h | h
    · nlinarith [Nat.mul_le_mul_left (J + 1) h]
    obtain rfl | hc : c = 1 ∨ 2 ≤ c := by omega
    · have : A + 1 < J := by nlinarith
      nlinarith [Nat.mul_le_mul_right A this]
    · nlinarith [Nat.mul_le_mul_right A h, Nat.mul_le_mul_left (A * A) hc, Nat.le_mul_self A]
  rw [show (n : ℤ) + (A + c : ℕ) - (n + c : ℕ) = A by omega]
  have hA : (0 : ℚ) < A := Nat.cast_pos.2 (by omega)
  have : (2 : ℚ) * n ≤ (J + 1) * A := mod_cast H
  rw [Int.cast_natCast, div_le_iff₀ hA]
  exact ⟨hA, by omega, by linarith⟩

lemma val (j : ℕ) (hj : 2 ≤ j) : ((T j - 1 : ℕ) : ℚ) / a (T j - 1) = j / 2 + 1 := by
  have s := sol j hj
  have ht := two_mul_T j
  obtain ⟨N, hN⟩ : ∃ N, T j = N + 1 := ⟨T j - 1, by omega⟩
  rw [hN, Nat.add_sub_cancel] at s ⊢
  have hk : A082183 N ≤ j := Nat.sInf_le ⟨by omega, N + 1, by omega⟩
  obtain ⟨h0, h1, h2⟩ := key (j + 1) N s.1 (by nlinarith [two_mul_T (j + 1)])
  push_cast at h2
  refine le_antisymm (by linarith) ?_
  rw [le_div_iff₀ h0]
  have : (a N : ℚ) ≤ j - 1 := mod_cast (by omega : a N ≤ j - 1)
  rw [hN] at ht
  have : (2 : ℚ) * (N + 1) = j * (j + 1) := mod_cast ht
  nlinarith

lemma records (n : ℕ) : IsRecord n ↔ ∃ j, 2 ≤ j ∧ n = T j - 1 := by
  refine ⟨fun ⟨hn, hr⟩ => ?_, ?_⟩
  · obtain ⟨j, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun j => n + 1 < T (j + 2))
      (Nat.not_lt.2 (Nat.succ_le_succ hn))
      ⟨n, show n + 1 < T (n + 2) by nlinarith [two_mul_T (n + 2)]⟩
    have s := sol (j + 2) (by omega)
    refine ⟨j + 2, by omega, by_contra fun h => ?_⟩
    have h3 := hr _ s.1 (by omega)
    have h4 := (key (j + 3) n hn h2).2.2
    rw [val _ (by omega)] at h3
    push_cast at h3 h4
    linarith
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(sol j hj).1, fun n' hn' _ => ?_⟩
    rw [val j hj]
    linarith [(key j n' hn' (by omega)).2.2]

end OMA.A332553Proof

open OMA.A332553Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a332553.main :=
  ⟨⟨records, val⟩, fun j _ n hn _ => by
    obtain ⟨h0, -, h⟩ := key j n hn (by omega)
    rw [div_le_iff₀ h0] at h
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
