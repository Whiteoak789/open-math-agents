import OMAStatements.S_oeis_a067274

open OMA.S_oeis_a067274
open scoped Classical

private noncomputable def P (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun p => IntRoots p.1 p.2

private lemma memP {n : ℕ} {b c : ℤ} : (b, c) ∈ P n ↔ -(n : ℤ) ≤ b ∧ b ≤ n ∧ -(n : ℤ) ≤ c ∧ c ≤ n ∧ IntRoots b c := by
  simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; tauto

private lemma memNew {n : ℕ} (hn : 1 ≤ n) {b c : ℤ} : (b, c) ∈ P n \ P (n - 1) ↔
    IntRoots b c ∧ -(n : ℤ) ≤ b ∧ b ≤ n ∧ -(n : ℤ) ≤ c ∧ c ≤ n ∧ (b = n ∨ b = -n ∨ c = n ∨ c = -n) := by
  rw [Finset.mem_sdiff, memP, memP, show ((n - 1 : ℕ) : ℤ) = n - 1 by omega]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩; refine ⟨h5, h1, h2, h3, h4, ?_⟩
    by_contra h; simp only [not_or] at h; exact h6 ⟨by omega, by omega, by omega, by omega, h5⟩
  · rintro ⟨h5, h1, h2, h3, h4, h6⟩; exact ⟨⟨h1, h2, h3, h4, h5⟩, fun ⟨_, _, _, _, _⟩ => by omega⟩

private lemma side {n r s : ℤ} (hn : 1 ≤ n) (h1 : r + s = n) (h2 : -n < r * s) (h3 : r * s < n) : r * s = 0 ∨ r * s = n - 1 := by
  have hs : s = n - r := by linarith
  subst hs
  rcases (show r ≤ -1 ∨ r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n ∨ n + 1 ≤ r by omega) with h | h | h | h | h | h | h
  · exfalso; nlinarith [mul_nonneg (show (0 : ℤ) ≤ -1 - r by linarith) (show (0 : ℤ) ≤ n by linarith), sq_nonneg (-1 - r)]
  · left; subst h; ring
  · right; subst h; ring
  · exfalso; nlinarith [mul_nonneg (show (0 : ℤ) ≤ r - 2 by linarith) (show (0 : ℤ) ≤ n - r - 2 by linarith)]
  · right; subst h; ring
  · left; subst h; ring
  · exfalso; nlinarith [mul_nonneg (show (0 : ℤ) ≤ r - n - 1 by linarith) (show (0 : ℤ) ≤ r by linarith)]

private lemma int_pm {x : ℤ} {m : ℕ} (h : x.natAbs = m) : x = m ∨ x = -(m : ℤ) :=
  (Int.natAbs_eq x).imp (fun hx => h ▸ hx) (fun hx => h ▸ hx)

theorem OMA.solution : type_of% @OMA.S_oeis_a067274.main := by
  intro n hn
  have hmono : P (n - 1) ⊆ P n := fun ⟨b, c⟩ h => by
    rw [memP] at h ⊢; have : ((n - 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact ⟨by omega, by omega, by omega, by omega, h.2.2.2.2⟩
  rw [show (a n : ℤ) - a (n - 1) = ((P n \ P (n - 1)).card : ℤ) by
    change ((P n).card : ℤ) - (P (n - 1)).card = _; rw [Finset.card_sdiff_of_subset hmono, Nat.cast_sub (Finset.card_le_card hmono)]]
  by_cases hp : n.Prime
  · simp only [hp, iff_true]
    have hp2 : (2 : ℤ) ≤ n := by exact_mod_cast hp.two_le
    have hnp : P n \ P (n - 1) = {((n : ℤ), 0), (-(n : ℤ), 0), ((n : ℤ), (n : ℤ) - 1), (-(n : ℤ), (n : ℤ) - 1),
        ((n : ℤ) - 1, -(n : ℤ)), (1 - (n : ℤ), -(n : ℤ))} := by
      ext ⟨b, c⟩; rw [memNew hp.one_le]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨r, s, rfl, rfl⟩, h1, h2, h3, h4, h5⟩
        by_cases hc : r * s = n ∨ r * s = -(n : ℤ)
        · have hab : r.natAbs * s.natAbs = n := by rw [← Int.natAbs_mul]; rcases hc with hc | hc <;> rw [hc] <;> simp
          have hpf : (r = 1 ∨ r = -1) ∧ (s = n ∨ s = -(n : ℤ)) ∨ (r = n ∨ r = -(n : ℤ)) ∧ (s = 1 ∨ s = -1) := by
            rcases hp.eq_one_or_self_of_dvd _ ⟨s.natAbs, hab.symm⟩ with h1 | h1
            · left; rw [h1, one_mul] at hab; exact ⟨by simpa using int_pm h1, int_pm hab⟩
            · right; rw [h1] at hab; exact ⟨int_pm h1, by simpa using int_pm (Nat.eq_of_mul_eq_mul_left hp.pos (hab.trans (mul_one n).symm))⟩
          clear h5 h3 h4
          rcases hpf with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> clear hab hc <;> ring_nf at h1 h2 ⊢ <;> first | omega | simp
        · rw [not_or] at hc
          have hlo : -(n : ℤ) < r * s := lt_of_le_of_ne h3 fun h => hc.2 h.symm
          have hhi : r * s < n := lt_of_le_of_ne h4 hc.1
          rcases (show -(r + s) = n ∨ -(r + s) = -(n : ℤ) by omega) with hb | hb
          · have := side (by omega : (1 : ℤ) ≤ n) (show -r + -s = n by linarith) (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg]); rw [neg_mul_neg] at this; omega
          · have := side (by omega : (1 : ℤ) ≤ n) (show r + s = n by linarith) hlo hhi; omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨0, -(n : ℤ), by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨0, n, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨-1, 1 - (n : ℤ), by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨1, (n : ℤ) - 1, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨1, -(n : ℤ), by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨-1, n, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
    rw [hnp]
    repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; omega)]
    rfl
  · simp only [hp, iff_false]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · have h1 : P 1 \ P (1 - 1) = {(1, 0), (-1, 0), (0, -1)} := by
        ext ⟨b, c⟩; rw [memNew le_rfl]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
        constructor
        · rintro ⟨⟨r, s, rfl, rfl⟩, h1, h2, h3, h4, h5⟩
          by_cases hc : r * s = 0
          · omega
          · have hab : r.natAbs * s.natAbs = 1 := by rw [← Int.natAbs_mul]; rcases (show r * s = 1 ∨ r * s = -1 by omega) with h | h <;> rw [h] <;> rfl
            rcases int_pm (Nat.eq_one_of_mul_eq_one_right hab) with rfl | rfl <;> rcases int_pm (Nat.eq_one_of_mul_eq_one_left hab) with rfl | rfl <;> norm_num at *
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨0, -1, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨⟨0, 1, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨⟨1, -1, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
      rw [h1]; decide
    · obtain ⟨d, ⟨e, rfl⟩, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
      have he2 : 2 ≤ e := by
        rcases Nat.lt_or_ge e 2 with h | h
        · interval_cases e <;> simp at hdn
        · exact h
      set N : ℕ := d * e with hN
      have zd : (2 : ℤ) * d ≤ N := by exact_mod_cast (by nlinarith : 2 * d ≤ d * e)
      have ze : (2 : ℤ) * e ≤ N := by exact_mod_cast (by nlinarith : 2 * e ≤ d * e)
      have z4 : (4 : ℤ) ≤ N := by exact_mod_cast (by nlinarith : 4 ≤ d * e)
      have zde : (d : ℤ) * e = N := by exact_mod_cast hN.symm
      have zd2 : (2 : ℤ) ≤ d := by exact_mod_cast hd2
      have ze2 : (2 : ℤ) ≤ e := by exact_mod_cast he2
      let S : Finset (ℤ × ℤ) := {((N : ℤ), 0), (-(N : ℤ), 0), ((N : ℤ), (N : ℤ) - 1), (-(N : ℤ), (N : ℤ) - 1),
        ((N : ℤ) - 1, -(N : ℤ)), (1 - (N : ℤ), -(N : ℤ)), ((e : ℤ) - d, -(N : ℤ))}
      have hsub : S ⊆ P N \ P (N - 1) := by
        rintro ⟨b, c⟩ hx; simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx; rw [memNew (by omega)]
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨0, -(N : ℤ), by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨0, N, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨-1, 1 - (N : ℤ), by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨1, (N : ℤ) - 1, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨1, -(N : ℤ), by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨-1, N, by ring, by ring⟩, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨⟨d, -(e : ℤ), by ring, by rw [← zde]; ring⟩, by omega, by omega, by omega, by omega, by omega⟩
      have hcard : S.card = 7 := by
        simp only [S]
        repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; omega)]
        rfl
      have := Finset.card_le_card hsub; omega
