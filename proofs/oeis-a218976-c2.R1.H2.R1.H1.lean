import OMAReductions.R_oeis_a218976_c2_R1_H2_R1

-- Source: OEIS A218976, https://oeis.org/A218976.
-- Six terms in Legendre's formula suffice for a uniform lower bound.
open OMA.S_oeis_a218976_c2

private def low (m : ℕ) : ℕ :=
  m / 5 + m / 25 + m / 125 + m / 625 + m / 3125 + m / 15625

private lemma low_eq (m : ℕ) :
    low m = ∑ i ∈ Finset.Ico 1 7, m / 5 ^ i := by
  rw [show Finset.Ico 1 7 = {1,2,3,4,5,6} by decide]
  simp [low, ← Nat.add_assoc]

private lemma count_le (p m : ℕ) (hp : p.Prime) (h : p ≤ 5) :
    low m ≤ m.factorial.factorization p := by
  rw [low_eq, Nat.factorization_factorial hp (show Nat.log p m < Nat.log p m + 7 by omega)]
  apply le_trans _ (Finset.sum_le_sum_of_subset (s := Finset.Ico 1 7) (by
    intro i hi
    simp only [Finset.mem_Ico] at *
    omega))
  apply Finset.sum_le_sum
  intro i _
  exact Nat.div_le_div_left (Nat.pow_le_pow_left h i) (pow_pos hp.pos _)

private lemma ten (k e : ℕ) (h : e ≤ low (k+9)) : 10 ^ e ∣ (k+9).factorial := by
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd ((show Nat.Coprime 2 5 by decide).pow e e)
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr
      (h.trans (count_le 2 _ Nat.prime_two (by decide)))
  · exact ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr
      (h.trans (count_le 5 _ (by decide) le_rfl))

private lemma reject (l : List ℕ) (x k : ℕ) (hk : 0 < k) (hu : k + 9 < 5 ^ 7)
    (h : low (k+9) < 2 + ((l ++ [x - 1]).map fun d => k / d).sum)
    (y : ℕ) (hy : 0 < y) (hya : Admissible (l ++ [y])) : x ≤ y := by
  by_contra! hlt
  have ha := hya k hk
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow] at ha
  have hb := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization
    (Nat.factorial_ne_zero (k+9))).mp (dvd_of_mul_left_dvd ha)
  rw [Nat.factorization_factorial (show Nat.Prime 5 by decide)
      (Nat.log_lt_of_lt_pow (by omega) hu), ← low_eq] at hb
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero] at h hb
  have : k / (x - 1) ≤ k / y := Nat.div_le_div_left (by omega) hy
  omega

private lemma drop_last (l : List ℕ) (x : ℕ) (h : Admissible (l ++ [x])) : Admissible l := by
  intro k hk
  apply dvd_trans _ (h k hk)
  apply pow_dvd_pow
  simp [List.sum_append]

private lemma extend (n : ℕ) (l : List ℕ) (x : ℕ) (hl : f n = l)
    (hx : 0 < x) (hs : ∀ y ∈ l, y < x) (ha : Admissible (l ++ [x]))
    (hm : ∀ y : ℕ, 0 < y → (∀ z ∈ l, z < y) → Admissible (l ++ [y]) → x ≤ y) :
    f (n+1) = l ++ [x] := by
  rw [f, hl]
  congr 2
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨hx, hs, ha⟩
  have hw := Nat.sInf_mem (s := {y : ℕ | 0 < y ∧ (∀ z ∈ l, z < y) ∧ Admissible (l ++ [y])})
    ⟨x, hx, hs, ha⟩
  exact hm _ hw.1 hw.2.1 hw.2.2

private def needed (k : ℕ) := 2 + (k/6 + k/16 + k/116 + k/241 + k/242 + k/491 + k/991 + k/2491 + k/3331)

-- The required count is nondecreasing. Test the upper end of each block
-- of five k values against the lower end of its factorial valuations.
set_option maxHeartbeats 3000000 in
private lemma blocks : ∀ i : Fin 100, ∀ j : Fin 100,
    let u := 100*i.val + j.val
    needed (5*u + 5) ≤ low (5*u + 10) := by
  decide +kernel

private lemma bound (k : ℕ) (hk : 0 < k) : needed k ≤ low (k+9) := by
  by_cases h : k ≤ 50000
  · let u := (k-1)/5
    have hu : u < 10000 := by unfold u; omega
    have hb := blocks ⟨u/100, by omega⟩ ⟨u%100, by omega⟩
    change needed (5*(100*(u/100)+u%100)+5) ≤ low (5*(100*(u/100)+u%100)+10) at hb
    rw [Nat.div_add_mod] at hb
    have h1 : k ≤ 5*u+5 := by unfold u; omega
    have h2 : 5*u+10 ≤ k+9 := by unfold u; omega
    refine le_trans ?_ (hb.trans ?_)
    · unfold needed
      gcongr
    · unfold low
      gcongr
  · unfold needed low
    linarith only [h, Nat.mul_div_le k 6,
      Nat.mul_div_le k 16,
      Nat.mul_div_le k 116,
      Nat.mul_div_le k 241,
      Nat.mul_div_le k 242,
      Nat.mul_div_le k 491,
      Nat.mul_div_le k 991,
      Nat.mul_div_le k 2491,
      Nat.mul_div_le k 3331,
      Nat.lt_mul_div_succ (k+9) (show 0 < 5 by decide),
      Nat.lt_mul_div_succ (k+9) (show 0 < 25 by decide),
      Nat.lt_mul_div_succ (k+9) (show 0 < 125 by decide),
      Nat.lt_mul_div_succ (k+9) (show 0 < 625 by decide),
      Nat.lt_mul_div_succ (k+9) (show 0 < 3125 by decide),
      Nat.lt_mul_div_succ (k+9) (show 0 < 15625 by decide)]

private lemma checked : Admissible [6, 16, 116, 241, 242, 491, 991, 2491, 3331] := by
  intro k hk
  apply ten
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ← Nat.add_assoc, needed] using bound k hk

private lemma ok8 : Admissible [6, 16, 116, 241, 242, 491, 991, 2491] :=
  drop_last [6, 16, 116, 241, 242, 491, 991, 2491] 3331 checked

private lemma ok7 : Admissible [6, 16, 116, 241, 242, 491, 991] :=
  drop_last [6, 16, 116, 241, 242, 491, 991] 2491 ok8

private lemma ok6 : Admissible [6, 16, 116, 241, 242, 491] :=
  drop_last [6, 16, 116, 241, 242, 491] 991 ok7

private lemma ok5 : Admissible [6, 16, 116, 241, 242] :=
  drop_last [6, 16, 116, 241, 242] 491 ok6

private lemma ok4 : Admissible [6, 16, 116, 241] :=
  drop_last [6, 16, 116, 241] 242 ok5

private lemma ok3 : Admissible [6, 16, 116] :=
  drop_last [6, 16, 116] 241 ok4

private lemma ok2 : Admissible [6, 16] :=
  drop_last [6, 16] 116 ok3

private lemma ok1 : Admissible [6] :=
  drop_last [6] 16 ok2

private lemma val1 : f 1 = [6] := by
  refine extend 0 [] 6 rfl (by decide) (by decide) ok1 ?_
  intro y hy hs ha
  exact reject [] 6 5 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val2 : f 2 = [6, 16] := by
  refine extend 1 [6] 16 val1 (by decide) (by decide) ok2 ?_
  intro y hy hs ha
  exact reject [6] 16 15 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val3 : f 3 = [6, 16, 116] := by
  refine extend 2 [6, 16] 116 val2 (by decide) (by decide) ok3 ?_
  intro y hy hs ha
  exact reject [6, 16] 116 115 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val4 : f 4 = [6, 16, 116, 241] := by
  refine extend 3 [6, 16, 116] 241 val3 (by decide) (by decide) ok4 ?_
  intro y hy hs ha
  exact reject [6, 16, 116] 241 240 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val5 : f 5 = [6, 16, 116, 241, 242] := by
  refine extend 4 [6, 16, 116, 241] 242 val4 (by decide) (by decide) ok5 ?_
  intro y hy hs ha
  exact hs 241 (by decide)

private lemma val6 : f 6 = [6, 16, 116, 241, 242, 491] := by
  refine extend 5 [6, 16, 116, 241, 242] 491 val5 (by decide) (by decide) ok6 ?_
  intro y hy hs ha
  exact reject [6, 16, 116, 241, 242] 491 490 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val7 : f 7 = [6, 16, 116, 241, 242, 491, 991] := by
  refine extend 6 [6, 16, 116, 241, 242, 491] 991 val6 (by decide) (by decide) ok7 ?_
  intro y hy hs ha
  exact reject [6, 16, 116, 241, 242, 491] 991 990 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val8 : f 8 = [6, 16, 116, 241, 242, 491, 991, 2491] := by
  refine extend 7 [6, 16, 116, 241, 242, 491, 991] 2491 val7 (by decide) (by decide) ok8 ?_
  intro y hy hs ha
  exact reject [6, 16, 116, 241, 242, 491, 991] 2491 2490 (by decide) (by decide) (by decide +kernel) y hy ha

private lemma val9 : f 9 = [6, 16, 116, 241, 242, 491, 991, 2491, 3331] := by
  refine extend 8 [6, 16, 116, 241, 242, 491, 991, 2491] 3331 val8 (by decide) (by decide) checked ?_
  intro y hy hs ha
  exact reject [6, 16, 116, 241, 242, 491, 991, 2491] 3331 9990 (by decide) (by decide) (by decide +kernel) y hy ha

theorem OMA.solution : OMA.R_oeis_a218976_c2_R1_H2_R1.H1 := by
  intro n hp hn hu h5
  have h : n = 1 ∨ n = 3 ∨ n = 7 ∨ n = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · rw [a, val1]
    decide
  · rw [a, val3]
    decide
  · rw [a, val7]
    decide
  · rw [a, val9]
    decide
